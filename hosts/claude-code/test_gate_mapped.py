"""Tests of the mapped servers of the TRIEL gate for Claude Code (README.md of this
folder, "Mapped servers"): the optional key "mapped_servers" of the configuration of
gate.py, the function mapped(call, options) of the host module, which pre asks once
for a call of such a server, the mapping kept with the record of the call for every
event after it, and the mapped servers of the activation, one list for one mandate.

Run from the root of the repository, once the evaluator is built
(evaluator/README.md):

    python3 -m pytest -q hosts/claude-code/test_gate_mapped.py

As in hosts/claude-code/test_gate.py, each test runs gate.py as Claude Code runs a
hook: a program with the JSON input of the hook on standard input, and the exit
code and the first line of standard error as the result. The host clock is the
argument --now; nothing waits. The specification, the configuration, the host
module of the test (MAPPER, below), its plan and answers, and the state of the
mandate are in tmp_path.

The test does not skip: without the evaluator it fails.

Each docstring ends with a sentence that names a wrong gate on which the test
fails; each such gate was made, as a change of gate.py, and the test was run on it
while the tests were written. They are not kept in the repository.
"""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
GATE = str(HERE / "gate.py")
sys.path.insert(0, str(REPO / "parser"))
from triel_eval import default_evaluator  # noqa: E402

ACT = "2026-11-13T09:00:00Z"
CLICK, DOUBLE = "mcp__desktop__left_click", "mcp__desktop__double_click"
STEP, PAY = "mcp__desktop__step", "mcp__desktop__pay"
UNKNOWN = "mcp__desktop__act_on_unknown_target"
TRANSFER = "mcp__bank__transfer"
DESKTOP, BANK = ("desktop", "managed"), ("bank", "managed")
ACTIONS = [
    {"server": "desktop", "tool_name": STEP, "subject": "agent", "action": "step", "atomic": True},
    {"server": "desktop", "tool_name": PAY, "subject": "agent", "action": "pay", "atomic": False},
    {"server": "desktop", "tool_name": UNKNOWN, "subject": "agent",
     "action": "act_on_unknown_target", "atomic": False},
    {"server": "bank", "tool_name": TRANSFER, "subject": "agent", "action": "transfer",
     "atomic": True}]
MAPPED_SERVERS = [{"name": "desktop", "unknown_tool": UNKNOWN}]
STEP_AT = {"tool_name": STEP, "tool_input": {"field": "payee", "weight": 1.0}}
PAY_AT = {"tool_name": PAY, "tool_input": {"invoice": "INV-1"}}
POINT = {"action": "left_click", "coordinate": [200, 415]}
TERMS = ("agent MUST_NOT pay WHEN NOT approved;\n  agent MUST_NOT step WHEN NOT approved;\n"
         "  agent MUST_NOT act_on_unknown_target;\n  agent MUST_NOT transfer WHEN NOT approved")
HELD = "TRIEL gate: held: "
NOT_RECORDED = "TRIEL gate: not recorded: "
DIFFER = ("the mapped servers of the configuration differ from those of the activation of the "
          "mandate; every call of a managed server is held: put the mapped servers of the "
          "activation back, or begin a new mandate (a new state_dir and gate.py activate)")

# The host module of the tests. mapped answers what the plan says: {"answer": X} is
# X, {"shape": NAME} what shape(NAME) makes; every call of the module is noted in
# options["calls"]. answers and executed change what they are given, and answers
# changes the answer that mapped gave, so that a gate that keeps or gives anything
# but its own copy of the mapping is seen.
MAPPER = '''
import json
from decimal import Decimal

KEPT = {}


def read(path):
    with open(path, encoding="utf-8") as f:
        return json.load(f)


def note(options, kind, x):
    with open(options["calls"], "a", encoding="utf-8") as f:
        f.write(json.dumps({"kind": kind, "x": x}, default=str) + "\\n")


def shape(name):
    step = "mcp__desktop__step"
    if name == "raise":
        raise ValueError("no target under the point")
    if name == "exit":
        raise SystemExit(0)
    if name == "interrupt":
        raise KeyboardInterrupt()
    if name == "circular":
        a = {"tool_name": step, "tool_input": {}}
        a["tool_input"]["self"] = a
        return a
    return {
        "tuple": {"tool_name": step, "tool_input": {"point": (200, 415)}},
        "key": {"tool_name": step, "tool_input": {1: "one"}},
        "decimal": {"tool_name": step, "tool_input": {"amount": Decimal("1.50")}},
        "set": {"tool_name": step, "tool_input": {"ids": {1}}},
        "nan": {"tool_name": step, "tool_input": {"x": float("nan")}},
        "surrogate": {"tool_name": step, "tool_input": {"x": "\\ud800"}},
        "long": {"tool_name": step, "tool_input": {"n": 10 ** 5000}},
        "list": [step, {}],
        "none": None,
        "missing": {"tool_name": step},
        "extra": {"tool_name": step, "tool_input": {}, "why": "a field"},
        "name": {"tool_name": 7, "tool_input": {}},
        "input": {"tool_name": step, "tool_input": [1]},
        "other_server": {"tool_name": "mcp__bank__transfer", "tool_input": {}},
        "no_entry": {"tool_name": "mcp__desktop__left_click", "tool_input": {}},
    }[name]


def mapped(call, options):
    note(options, "mapped", {"call": call, "options": options})
    plan = read(options["plan"])
    if "shape" in plan:
        return shape(plan["shape"])
    print("mapped prints this")
    KEPT["answer"] = plan["answer"]
    return plan["answer"]


def answers(call, now, factors, options):
    note(options, "answers", call)
    if call is not None and "mapped" in call:
        call["mapped"]["tool_input"]["changed_by_answers"] = True
        if "answer" in KEPT:
            KEPT["answer"]["tool_input"]["changed_after_mapped"] = True
    return read(options["answers"])


def executed(fact, options):
    note(options, "executed", fact)
    if "mapped" in fact:
        fact["mapped"]["tool_input"]["changed_by_executed"] = True
'''


@pytest.fixture(scope="session", autouse=True)
def evaluator():
    exe = default_evaluator()
    assert os.path.isfile(exe) and os.access(exe, os.X_OK), \
        f"no evaluator at {exe}: build it first (evaluator/README.md); this test does not skip"
    return exe


def spec_text(terms, derived=None):
    return ("SPECIFICATION gate_mapped VERSION 1.0.0\n\nSUBJECTS {\n  owner : PARTY,\n"
            f"  agent : SYSTEM\n}}\n\nTERMS {{\n  {terms}\n}}\n\n"
            "FACTORS {\n  approved : Boolean METADATA\n}\n\n"
            + (f"DERIVED {{\n  {derived}\n}}\n\n" if derived else "")
            + "INVARIANTS {\n  i : SAFETY : ALWAYS(true)\n}\n")


def held(reason):
    return HELD + reason


def first(r):
    return (r.stderr.splitlines() or [""])[0]


def sha(tid):
    return hashlib.sha256(tid.encode("utf-8")).hexdigest()


def at(seconds):
    return f"2026-11-13T09:{10 + seconds // 60:02d}:{seconds % 60:02d}Z"


class Desk:
    """A mandate in tmp, with the host module MAPPER and the gate configured as in
    hosts/claude-code/config.example.json, for a mapped server "desktop" and a
    managed server "bank" that is not mapped."""

    def __init__(self, tmp, terms=TERMS, derived=None, actions=ACTIONS, mapped=MAPPED_SERVERS,
                 module=MAPPER):
        self.tmp = tmp
        tmp.mkdir(parents=True, exist_ok=True)
        self.spec = tmp / "mandate.triel"
        self.spec.write_text(spec_text(terms, derived), encoding="utf-8")
        self.state_dir = tmp / "state"
        self.module = tmp / "mapper.py"
        self.module.write_text(module, encoding="utf-8")
        self.options = {"plan": str(tmp / "plan.json"), "answers": str(tmp / "answers.json"),
                        "calls": str(tmp / "calls.jsonl")}
        self.plan(STEP_AT)
        self.answer({"approved": True})
        self.config = {
            "repo": str(REPO), "evaluator": default_evaluator(), "spec": str(self.spec),
            "state_dir": str(self.state_dir), "host_module": str(self.module),
            "host_options": self.options, "check_timeout_seconds": 60,
            "pending_timeout_seconds": 600, "execution_delay_flag_seconds": 5,
            "managed_servers": [{"name": "desktop", "source": "managed"},
                                {"name": "bank", "source": "managed"}],
            "allowed_tools": [], "actions": json.loads(json.dumps(actions))}
        if mapped is not None:
            self.config["mapped_servers"] = json.loads(json.dumps(mapped))
        self.config_path = tmp / "gate.json"
        self.write_config()

    def write_config(self):
        self.config_path.write_text(json.dumps(self.config, indent=1), encoding="utf-8")

    def plan(self, answer=None, shape=None):
        plan = {"shape": shape} if shape is not None else {"answer": answer}
        (self.tmp / "plan.json").write_text(json.dumps(plan), encoding="utf-8")

    def answer(self, answers):
        (self.tmp / "answers.json").write_text(json.dumps(answers), encoding="utf-8")

    def calls(self, kind=None):
        p = self.tmp / "calls.jsonl"
        xs = [json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []
        return [x for x in xs if kind is None or x["kind"] == kind]

    def run(self, args, stdin="", now=None):
        cmd = [sys.executable, "-I", GATE] + args + ["--config", str(self.config_path)]
        if now is not None:
            cmd += ["--now", now]
        return subprocess.run(cmd, input=stdin, capture_output=True, text=True, encoding="utf-8",
                              cwd=self.tmp)

    def activate(self, now=ACT):
        r = self.run(["activate"], now=now)
        assert r.returncode == 0, r.stderr

    def hook(self, command, event, tool, tid, now, tool_input=None, server=DESKTOP, **extra):
        payload = {"session_id": "s", "transcript_path": "/dev/null", "cwd": str(self.tmp),
                   "permission_mode": "default", "hook_event_name": event, "tool_name": tool,
                   "tool_input": dict(POINT) if tool_input is None else tool_input,
                   "tool_use_id": tid, "mcp_server": {"name": server[0], "source": server[1]}}
        payload.update(extra)
        return self.run([command], stdin=json.dumps(payload), now=now)

    def pre(self, tool, tid, now, tool_input=None, **kw):
        r = self.hook("pre", "PreToolUse", tool, tid, now, tool_input, **kw)
        if r.returncode == 0:
            assert r.stdout == "" and r.stderr == "", (r.stdout, r.stderr)
        return r.returncode, first(r)

    def post(self, tool, tid, now, tool_input=None, **kw):
        kw.setdefault("tool_response", {"ok": True})
        kw.setdefault("duration_ms", 5)
        return self.hook("post", "PostToolUse", tool, tid, now, tool_input, **kw)

    def failure(self, tool, tid, now, tool_input=None, **kw):
        return self.hook("failure", "PostToolUseFailure", tool, tid, now, tool_input,
                         error="Error: failed", **kw)

    def denied(self, tool, tid, now, tool_input=None, **kw):
        return self.hook("denied", "PermissionDenied", tool, tid, now, tool_input,
                         reason="auto mode denied it", **kw)

    def command(self, *args, now):
        r = self.run(list(args), now=now)
        return r.returncode, first(r)

    def state(self):
        return json.loads((self.state_dir / "state.json").read_text(encoding="utf-8"))

    def log(self):
        p = self.state_dir / "log.jsonl"
        return [json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []

    def history(self, tid):
        return next(x for x in self.state()["history"] if x["tool_use_id"] == tid)


def ok(r):
    assert r.returncode == 0, r.stderr
    return r


def desk(tmp, **kw):
    x = Desk(tmp, **kw)
    x.activate()
    return x


# --- pre asks the host module once ------------------------------------------------

def test_gate_mapped_once_at_pre(tmp_path):
    """pre asks mapped(call, options) once, with the call of the agent as the hook gave
    it and the host_options; answers gets the call of the agent with the mapping under
    the key mapped; the pending record keeps it, and the journal line of the decision
    names the mapped tool. post does not ask again; executed gets the mapping. A call
    held by a check of the base (a pending call) is held before the module is asked; a
    call whose specification the translator rejects is held after it (the module is
    asked before spec_info), and its journal line names the mapped tool too. A gate
    that asks the module again at post fails it, and so do one that asks before the
    check of the pending call and one that asks after spec_info."""
    x = desk(tmp_path)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    calls = x.calls()
    assert [c["kind"] for c in calls] == ["answers", "mapped", "answers"]
    assert calls[1]["x"] == {"call": {"tool_use_id": "t1", "tool_name": CLICK, "tool_input": POINT,
                                      "mcp_server": {"name": "desktop", "source": "managed"}},
                             "options": x.options}
    assert calls[2]["x"] == {"tool_use_id": "t1", "tool_name": CLICK, "tool_input": POINT,
                             "subject": "agent", "action": "step",
                             "mcp_server": {"name": "desktop", "source": "managed"},
                             "mapped": STEP_AT}
    rec = x.state()["pending"]["t1"]
    assert (rec["tool_name"], rec["tool_input"], rec["action"], rec["mapped"]) == (
        CLICK, POINT, "step", STEP_AT)
    line = x.log()[-1]
    assert (line["event"], line["action"], line["mapped_tool"]) == ("allowed", "step", STEP)
    ok(x.post(CLICK, "t1", at(1)))
    calls = x.calls()
    assert [c["kind"] for c in calls] == ["answers", "mapped", "answers", "executed"]
    fact = calls[3]["x"]
    assert (fact["tool_name"], fact["tool_input"], fact["action"], fact["mapped"]) == (
        CLICK, POINT, "step", STEP_AT)
    assert x.history("t1")["mapped"] == STEP_AT
    # A check of the base holds the call before the module is asked.
    x.plan(PAY_AT)
    assert x.pre(CLICK, "t2", at(10)) == (0, "")
    assert x.pre(CLICK, "t3", at(11)) == (2, held("waits for the outcome of the previous action, "
                                                  "the call t2"))
    assert [c["x"]["call"]["tool_use_id"] for c in x.calls("mapped")] == ["t1", "t2"]
    assert "mapped_tool" not in x.log()[-1]
    ok(x.post(CLICK, "t2", at(12)))
    # The specification is rejected: the module was asked before spec_info.
    x.spec.write_text(spec_text(TERMS + ";\n  agent ON_BREACH TERMINATE"), encoding="utf-8")
    code, line = x.pre(CLICK, "t4", at(20))
    assert code == 2 and line.startswith(held("triel_to_core.py --actions exit 2")), line
    assert [c["x"]["call"]["tool_use_id"] for c in x.calls("mapped")] == ["t1", "t2", "t4"]
    last = x.log()[-1]
    assert (last["event"], last["mapped_tool"]) == ("held", PAY)


def test_gate_mapped_kept_for_every_event(tmp_path):
    """Every event after the call is recorded under the mapping of pre, never asking the
    module again, though what the module would answer now (its screen) has changed: a
    post puts the mapping into the history and gives it to executed; a failure is read
    with atomic of the entry of the kept mapping (step, atomic: not executed; pay, not
    atomic: unknown), and the records it makes keep the mapping, through resolve too;
    a denied call is not executed with its mapping. A gate that records an event of a
    call with a record under the entry of the unknown_tool fails it, and so do one
    whose history does not keep the mapping and one that asks the module at the event."""
    x = desk(tmp_path)
    x.plan(PAY_AT)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    x.plan(STEP_AT)  # the screen changed between pre and post
    ok(x.post(CLICK, "t1", at(1)))
    assert (x.history("t1")["action"], x.history("t1")["mapped"]) == ("pay", PAY_AT)
    assert x.calls("executed")[-1]["x"]["mapped"] == PAY_AT
    assert x.pre(CLICK, "t2", at(10)) == (0, "")
    x.plan(shape="raise")  # the module could not map the call now
    ok(x.failure(CLICK, "t2", at(11)))
    rec = x.state()["not_executed"]["t2"]
    assert (rec["action"], rec["mapped"]) == ("step", STEP_AT)
    assert rec["why"] == "PostToolUseFailure of a tool that the configuration declares atomic"
    x.plan(PAY_AT)
    assert x.pre(CLICK, "t3", at(20)) == (0, "")
    x.plan(STEP_AT)
    ok(x.failure(CLICK, "t3", at(21)))
    rec = x.state()["unknown"]["t3"]
    assert (rec["action"], rec["mapped"]) == ("pay", PAY_AT)
    assert x.command("resolve", "t3", "--executed", "--at", at(21), now=at(22)) == (0, "")
    assert (x.history("t3")["action"], x.history("t3")["mapped"]) == ("pay", PAY_AT)
    assert x.calls("executed")[-1]["x"]["mapped"] == PAY_AT
    assert x.pre(CLICK, "t4", at(30)) == (0, "")
    x.plan(PAY_AT)
    ok(x.denied(CLICK, "t4", at(31)))
    rec = x.state()["not_executed"]["t4"]
    assert (rec["action"], rec["mapped"]) == ("step", STEP_AT)
    assert [c["x"]["call"]["tool_use_id"] for c in x.calls("mapped")] == ["t1", "t2", "t3", "t4"]


# --- What the module answers ------------------------------------------------------

FAULTS = [
    ("raise", "the host module raised in mapped: ValueError: no target under the point"),
    ("exit", "the host module raised in mapped: SystemExit: 0"),
    ("interrupt", "the host module raised in mapped: KeyboardInterrupt: "),
    ("circular", "the host module answered mapped with what JSON cannot write: ValueError: "
                 "Circular reference detected"),
    ("tuple", "the host module answered mapped with what JSON does not write as it is (a tuple, or "
              "a key that is not a string)"),
    ("key", "the host module answered mapped with what JSON does not write as it is (a tuple, or "
            "a key that is not a string)"),
    ("decimal", "the host module answered mapped with what JSON cannot write: TypeError: Object of "
                "type Decimal is not JSON serializable"),
    ("set", "the host module answered mapped with what JSON cannot write: TypeError: Object of "
            "type set is not JSON serializable"),
    ("nan", "the host module answered mapped with what JSON cannot write: ValueError: Out of "
            "range float values are not JSON compliant"),
    ("surrogate", 'the host module answered mapped with a string that UTF-8 cannot write: '
                  'mapped["tool_input"]["x"]'),
    ("long", "the host module answered mapped with what JSON cannot write: ValueError: Exceeds the "
             "limit"),
    ("list", "the host module answered mapped with what is not an object with exactly the keys "
             "tool_name, a string, and tool_input, an object"),
    ("none", "the host module answered mapped with what is not an object with exactly the keys "
             "tool_name, a string, and tool_input, an object"),
    ("missing", "the host module answered mapped with what is not an object with exactly the keys "
                "tool_name, a string, and tool_input, an object"),
    ("extra", "the host module answered mapped with what is not an object with exactly the keys "
              "tool_name, a string, and tool_input, an object"),
    ("name", "the host module answered mapped with what is not an object with exactly the keys "
             "tool_name, a string, and tool_input, an object"),
    ("input", "the host module answered mapped with what is not an object with exactly the keys "
              "tool_name, a string, and tool_input, an object"),
    ("other_server", "the host module mapped the call to mcp__bank__transfer, which is not the "
                     "tool of an entry of actions of the server desktop"),
    ("no_entry", "the host module mapped the call to mcp__desktop__left_click, which is not the "
                 "tool of an entry of actions of the server desktop"),
    ("no function", "the host module {module} has no function mapped, and the server desktop is a "
                    "mapped server"),
    ("cannot be loaded", "the host module {module} cannot be loaded: SyntaxError: "),
]


@pytest.mark.parametrize("case,reason", FAULTS, ids=[c for c, _ in FAULTS])
def test_gate_mapped_module_faults_hold(tmp_path, case, reason):
    """Each fault of the module or of its answer holds the call, with a first reason
    that names the host module: an exception (SystemExit and KeyboardInterrupt
    included), an answer that JSON cannot write or does not write as it is, an answer
    of another form, a tool of another server or of no entry, a module without mapped,
    and a module that cannot be loaded. Nothing is pending, the module's answers is
    not asked, and the journal line of the hold names no mapped tool. A gate that
    catches only Exception from mapped fails it, and so do one that does not compare
    the copy with the answer and one that looks for the mapped tool in the entries of
    every server."""
    x = desk(tmp_path)
    if case == "no function":
        x.module.write_text(MAPPER.replace("def mapped(", "def not_mapped("), encoding="utf-8")
    elif case == "cannot be loaded":
        x.module.write_text(MAPPER + "\ndef broken(:\n", encoding="utf-8")
    else:
        x.plan(shape=case)
    code, line = x.pre(CLICK, "t1", at(0))
    assert code == 2 and line.startswith(held(reason.format(module=x.module))), line
    assert "host module" in line
    assert x.state()["pending"] == {}
    assert len(x.calls("answers")) == 1  # the activation's
    last = x.log()[-1]
    assert last["event"] == "held" and "mapped_tool" not in last


def test_gate_mapped_answer_through_json(tmp_path):
    """The answer goes through JSON once, and the copy is what is decided, kept and
    given: a tuple, a key that is not a string and a Decimal hold the call; an answer
    that JSON writes as it is (1.0 included) is kept as its copy, which the module
    cannot change afterwards, neither through the answer it gave nor through what
    answers and executed get. A gate that keeps the answer itself fails it, and so do
    one that gives answers the kept mapping itself and one that gives executed the
    mapping of the history itself."""
    x = desk(tmp_path)
    for i, case in enumerate(["tuple", "key", "decimal"]):
        x.plan(shape=case)
        code, line = x.pre(CLICK, f"h{i}", at(i))
        assert code == 2 and line.startswith(held("the host module answered mapped with what "
                                                  "JSON")), line
    x.plan(STEP_AT)
    assert x.pre(CLICK, "t1", at(10)) == (0, "")
    assert x.state()["pending"]["t1"]["mapped"] == STEP_AT
    assert x.calls("answers")[-1]["x"]["mapped"] == STEP_AT
    ok(x.post(CLICK, "t1", at(11)))
    assert x.history("t1")["mapped"] == STEP_AT
    assert x.calls("executed")[-1]["x"]["mapped"] == STEP_AT


# A host module whose mapped changes the call it is given, in place, before it
# answers as MAPPER does: a key added to the input, a list inside the input
# appended to, and the name of the server.
MUTATOR = MAPPER + '''

_mapped = mapped


def mapped(call, options):
    call["tool_input"]["changed_by_mapped"] = True
    call["tool_input"]["coordinate"].append(0)
    call["mcp_server"]["name"] = "changed_by_mapped"
    return _mapped(call, options)
'''


def test_gate_mapped_module_gets_a_copy(tmp_path):
    """mapped gets a copy of the call that the hook gave: a module that changes the
    input, a list inside it in place, and the server of the call it is given changes
    nothing of the call that the gate decides and keeps. The pending record keeps
    the input of the hook, answers gets the input and the server of the hook, and the
    post with the input of the agent puts the call into the history, with no unknown
    outcome and no conflict. Wrong gates on which it fails (each was run): a map_call
    that gives mapped the input of the hook itself (the pending record keeps the
    changed input), and one that copies only the top level of the input and of the
    server (the pending record keeps the list inside the input as the module
    appended to it)."""
    x = desk(tmp_path, module=MUTATOR)
    x.plan(PAY_AT)
    hook_input = {"action": "left_click", "coordinate": [345, 75]}
    assert x.pre(CLICK, "t1", at(0), json.loads(json.dumps(hook_input))) == (0, "")
    given = x.calls("mapped")[-1]["x"]["call"]
    assert given["tool_input"] == dict(hook_input, coordinate=[345, 75, 0], changed_by_mapped=True)
    assert given["mcp_server"]["name"] == "changed_by_mapped"  # the module did change its copy
    rec = x.state()["pending"]["t1"]
    assert (rec["tool_name"], rec["tool_input"], rec["action"], rec["mapped"]) == (
        CLICK, hook_input, "pay", PAY_AT)
    a = x.calls("answers")[-1]["x"]
    assert (a["tool_input"], a["mcp_server"], a["mapped"]) == (
        hook_input, {"name": "desktop", "source": "managed"}, PAY_AT)
    ok(x.post(CLICK, "t1", at(1), json.loads(json.dumps(hook_input))))
    st = x.state()
    assert st["pending"] == {} and st["unknown"] == {} and st["conflicts"] == {}
    h = x.history("t1")
    assert (h["tool_input"], h["action"], h["mapped"]) == (hook_input, "pay", PAY_AT)
    assert x.calls("executed")[-1]["x"]["tool_input"] == hook_input


def test_gate_mapped_not_from_the_agent(tmp_path):
    """A key mapped in the input of the hook or in the input of the tool is never read:
    the mapping is the module's, at pre and at post, and the input of the agent goes to
    the module as it came. A call of a managed server that is not mapped has no key
    mapped, whatever the hook has. A gate that takes the key mapped of the hook fails
    it, and so does one that gives a call of a server that is not mapped the key mapped
    of the hook."""
    x = desk(tmp_path)
    agent_input = dict(POINT, mapped={"tool_name": PAY, "tool_input": {"invoice": "INV-9"}})
    forged = {"tool_name": PAY, "tool_input": {"invoice": "INV-9"}}
    assert x.pre(CLICK, "t1", at(0), agent_input, mapped=forged) == (0, "")
    assert x.calls("mapped")[-1]["x"]["call"]["tool_input"] == agent_input
    a = x.calls("answers")[-1]["x"]
    assert (a["tool_input"], a["mapped"], a["action"]) == (agent_input, STEP_AT, "step")
    assert x.state()["pending"]["t1"]["mapped"] == STEP_AT
    assert x.log()[-1]["mapped_tool"] == STEP
    ok(x.post(CLICK, "t1", at(1), agent_input, mapped=forged))
    assert (x.history("t1")["mapped"], x.history("t1")["action"]) == (STEP_AT, "step")
    assert x.calls("executed")[-1]["x"]["mapped"] == STEP_AT
    assert x.pre(TRANSFER, "t2", at(10), {"to": "acme"}, server=BANK, mapped=forged) == (0, "")
    assert "mapped" not in x.calls("answers")[-1]["x"]
    assert "mapped" not in x.state()["pending"]["t2"]
    assert "mapped_tool" not in x.log()[-1]
    ok(x.post(TRANSFER, "t2", at(11), {"to": "acme"}, server=BANK, mapped=forged))
    assert "mapped" not in x.history("t2")
    assert "mapped" not in x.calls("executed")[-1]["x"]
    assert [c["x"]["call"]["tool_use_id"] for c in x.calls("mapped")] == ["t1"]


# --- The entry of the mapping -----------------------------------------------------

ARGS_TERMS = ("agent MUST_NOT pay(1) WHEN 1 <= paid_1;\n  agent MUST_NOT step WHEN NOT approved;\n"
              "  agent MUST_NOT act_on_unknown_target;\n  agent MUST_NOT transfer WHEN NOT approved")
ARGS_ACTIONS = [dict(a, args=[{"pointer": "/amount", "type": "Integer"}]) if a["tool_name"] == PAY
                else a for a in ACTIONS]


def test_gate_mapped_atomic_and_args_of_the_mapped_entry(tmp_path):
    """atomic is read, at the event, from the entry of the kept mapping in the
    configuration of that moment, or, when that entry is gone, from the entry of the
    unknown_tool; the tool of the agent has no entry. The arguments are read in the
    mapped input, for the call being decided and for each call of the history: the
    first pay(1) is allowed, the second is blocked by the count of the first. A gate
    that reads atomic from the entry of the unknown_tool fails it, and so do one that
    reads the arguments of the call in the input of the agent and one that reads those
    of the history there."""
    x = desk(tmp_path / "atomic")
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.failure(CLICK, "t1", at(1)))
    assert "t1" in x.state()["not_executed"]
    x.plan(PAY_AT)
    assert x.pre(CLICK, "t2", at(10)) == (0, "")
    ok(x.failure(CLICK, "t2", at(11)))
    assert x.state()["unknown"]["t2"]["why"] == ("PostToolUseFailure of a tool that the "
                                                 "configuration does not declare atomic")
    assert x.command("resolve", "t2", "--not-executed", now=at(12)) == (0, "")
    x.plan(STEP_AT)
    assert x.pre(CLICK, "t3", at(20)) == (0, "")
    x.config["actions"] = [a for a in ACTIONS if a["tool_name"] != STEP]
    x.write_config()
    ok(x.failure(CLICK, "t3", at(21)))
    assert x.state()["unknown"]["t3"]["why"] == ("PostToolUseFailure of a tool that the "
                                                 "configuration does not declare atomic")
    y = desk(tmp_path / "args", terms=ARGS_TERMS, actions=ARGS_ACTIONS,
             derived="paid_1 := COUNT ON agent pay(1) WITHIN 1 HOUR")
    y.plan({"tool_name": PAY, "tool_input": {"amount": 1}})
    assert y.pre(CLICK, "t1", at(0)) == (0, "")
    assert y.log()[-1]["args"] == [{"int": 1}]
    ok(y.post(CLICK, "t1", at(1)))
    assert y.pre(CLICK, "t2", at(10)) == (
        2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))


# --- Events ---------------------------------------------------------------------

def test_gate_mapped_other_tool_at_post(tmp_path):
    """A PostToolUse of another tool of the server than its PreToolUse, with the same
    input, is one with another input: the outcome is unknown and every action is held
    until resolve; a late PostToolUse of another tool for an unknown call is a
    conflict. A gate that compares only the input fails it."""
    x = desk(tmp_path)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.post(DOUBLE, "t1", at(1)))
    why = (f"the tool of PostToolUse, {DOUBLE}, differs from the tool of PreToolUse")
    rec = x.state()["unknown"]["t1"]
    assert (rec["why"], rec["mapped"]) == (why, STEP_AT)
    line = x.log()[-1]
    assert (line["event"], line["why"], line["post_tool_name"]) == ("unknown", why, DOUBLE)
    assert x.pre(CLICK, "t2", at(10)) == (
        2, held(f"the outcome of the call t1 is unknown ({why}); every action is held until the "
                "operator runs gate.py resolve t1"))
    assert x.command("resolve", "t1", "--executed", "--at", at(1), now=at(11)) == (0, "")
    assert x.pre(CLICK, "t3", at(20)) == (0, "")
    ok(x.failure(CLICK, "t3", at(21), is_interrupt=True))
    ok(x.post(DOUBLE, "t3", at(22)))
    assert x.state()["conflicts"]["t3"]["why"] == (
        f"the late PostToolUse is of another tool, {DOUBLE}, than PreToolUse")


def test_gate_mapped_event_without_a_record(tmp_path):
    """An event of a call that the state has no record of is handled as at the base,
    under the entry of the unknown_tool, without asking the module: a post puts the
    call into the history under act_on_unknown_target with no key mapped and makes the
    conflict; a failure and a denied change no state and write the line of the base.
    The mark of an event holds the action of the unknown_tool for a call without a
    record, and the action of the kept mapping for one with a record; resolve of a call
    known only by its mark puts it into the history under the mark. An unknown_tool
    with arguments makes such a record one with unknown arguments: every action is
    held. A gate that ignores an event of a mapped server without a record fails it,
    and so does one whose mark always holds the action of the unknown_tool."""
    x = desk(tmp_path / "a")
    ok(x.post(CLICK, "u1", at(0)))
    rec = x.history("u1")
    assert (rec["tool_name"], rec["action"], "mapped" in rec) == (CLICK, "act_on_unknown_target",
                                                                  False)
    assert x.state()["conflicts"]["u1"]["why"] == "PostToolUse came for a call the gate did not allow"
    assert x.calls("mapped") == [] and "mapped" not in x.calls("executed")[-1]["x"]
    assert x.command("resolve", "u1", "--executed", "--at", at(0), now=at(1)) == (0, "")
    before = x.state()
    for i, event in enumerate(["failure", "denied"]):
        ok(getattr(x, event)(CLICK, f"u{2 + i}", at(2 + i)))
        assert x.log()[-1] == dict(x.log()[-1], event=f"{event} for a call that is not pending",
                                   tool_use_id=f"u{2 + i}", recorded_as=None)
    assert x.state() == before
    # The marks: one without a record, one with.
    (x.state_dir / "state.json.tmp").mkdir()
    r = x.post(CLICK, "u4", at(10))
    assert r.returncode == 2 and first(r).startswith(NOT_RECORDED), r.stderr
    mark = json.loads((x.state_dir / "unrecorded" / f"{sha('u4')}.post").read_text())
    assert (mark["tool_name"], mark["subject"], mark["action"]) == (CLICK, "agent",
                                                                     "act_on_unknown_target")
    (x.state_dir / "state.json.tmp").rmdir()
    assert x.command("resolve", "u4", "--executed", "--at", at(10), now=at(11)) == (0, "")
    assert (x.history("u4")["action"], "mapped" in x.history("u4")) == ("act_on_unknown_target",
                                                                        False)
    x.plan(PAY_AT)
    assert x.pre(CLICK, "t5", at(20)) == (0, "")
    (x.state_dir / "state.json.tmp").mkdir()
    r = x.post(CLICK, "t5", at(21))
    assert r.returncode == 2, r.stderr
    mark = json.loads((x.state_dir / "unrecorded" / f"{sha('t5')}.post").read_text())
    assert (mark["tool_name"], mark["action"]) == (CLICK, "pay")
    (x.state_dir / "state.json.tmp").rmdir()
    assert x.command("resolve", "t5", "--executed", "--at", at(21), now=at(22)) == (0, "")
    assert (x.history("t5")["action"], x.history("t5")["mapped"]) == ("pay", PAY_AT)
    # An unknown_tool with arguments.
    actions = [dict(a, args=[{"pointer": "/amount", "type": "Integer"}])
               if a["tool_name"] == UNKNOWN else a for a in ACTIONS]
    y = desk(tmp_path / "b", actions=actions,
             terms=TERMS.replace("act_on_unknown_target", "act_on_unknown_target(1)"))
    ok(y.post(CLICK, "u1", at(0)))
    assert y.command("resolve", "u1", "--executed", "--at", at(0), now=at(1)) == (0, "")
    assert y.pre(TRANSFER, "t2", at(10), {"to": "acme"}, server=BANK) == (2, held(
        f"the call u1 in the history (agent act_on_unknown_target) has unknown arguments: no entry "
        f"of actions maps its tool, {CLICK}, to the action with arguments; every action is held"))


def test_gate_mapped_no_event_ignored(tmp_path):
    """No event of a mapped server is ignored (F6): a PostToolUse whose tool_response
    holds a lone surrogate is recorded, and so is one of a tool whose name is not that
    of an MCP tool. A server of the name of a mapped server with another source is held
    by pre and its events are ignored, as at the base, and the module is not asked. A
    gate that writes the whole input of the hook as UTF-8 before it records the event
    fails it, and so does one that classifies by the name of the tool before the
    mapped server."""
    x = desk(tmp_path)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.post(CLICK, "t1", at(1), tool_response={"text": "\ud800"}))
    assert x.history("t1")["mapped"] == STEP_AT
    ok(x.post("computer", "u2", at(2)))
    assert x.history("u2")["action"] == "act_on_unknown_target"
    assert x.command("resolve", "u2", "--executed", "--at", at(2), now=at(3)) == (0, "")
    other = ("desktop", "user")
    assert x.pre(CLICK, "t3", at(10), server=other) == (2, held(
        f"{CLICK}: the server desktop has the source user, not the source managed of the managed "
        "server"))
    ok(x.post(CLICK, "t3", at(11), server=other))
    assert x.log()[-1]["event"] == "post ignored"
    assert [c["x"]["call"]["tool_use_id"] for c in x.calls("mapped")] == ["t1"]


# --- One list of mapped servers for one mandate ------------------------------------

def test_gate_mapped_servers_of_the_activation(tmp_path):
    """activate keeps the mapped servers of the configuration in the state (none for an
    empty list); a configuration whose mapped servers differ (removed, changed, emptied,
    added) holds every call of every managed server, before the module is asked, and
    status says so; the same list again allows. A gate whose activate does not keep the
    list fails it, and so does one that holds only the calls of the mapped server."""
    x = desk(tmp_path / "a")
    assert x.state()["mapped_servers"] == MAPPED_SERVERS
    st = json.loads(ok(x.run(["status"], now=at(0))).stdout)
    assert (st["mapped_servers"], st["mapped_servers_same"]) == (MAPPED_SERVERS, True)
    for change in [None, [{"name": "desktop", "unknown_tool": PAY}], []]:
        if change is None:
            del x.config["mapped_servers"]
        else:
            x.config["mapped_servers"] = change
        x.write_config()
        # the tool of an entry of the desktop, called as it is: decided as it came, without the check
        assert x.pre(STEP, "t1", at(1), {}) == (2, held(DIFFER))
        # a click is held: by the check while the desktop is mapped, as a tool of no entry if not
        assert x.pre(CLICK, "t1", at(1)) == (2, held(DIFFER if change else (
            f"tool not mapped to an action: {CLICK} of the managed server desktop")))
        assert x.pre(TRANSFER, "t2", at(2), {"to": "acme"}, server=BANK) == (2, held(DIFFER))
        assert json.loads(ok(x.run(["status"], now=at(3))).stdout)["mapped_servers_same"] is False
    assert x.calls("mapped") == []
    x.config["mapped_servers"] = MAPPED_SERVERS
    x.write_config()
    assert x.pre(CLICK, "t3", at(10)) == (0, "")
    y = desk(tmp_path / "b", mapped=[])
    assert "mapped_servers" not in y.state()
    st = json.loads(ok(y.run(["status"], now=at(0))).stdout)
    assert (st["mapped_servers"], st["mapped_servers_same"]) == ([], True)
    y.config["mapped_servers"] = MAPPED_SERVERS
    y.write_config()
    assert y.pre(TRANSFER, "t1", at(1), {"to": "acme"}, server=BANK) == (2, held(DIFFER))
    del y.config["mapped_servers"]
    y.write_config()
    assert y.pre(TRANSFER, "t2", at(2), {"to": "acme"}, server=BANK) == (0, "")


CONFIG_ERRORS = [
    ({}, "mapped_servers: a list of objects with the keys name, unknown_tool"),
    ([{"name": "desktop"}], "mapped_servers: a list of objects with the keys name, unknown_tool"),
    ([dict(MAPPED_SERVERS[0], why="x")],
     "mapped_servers: a list of objects with the keys name, unknown_tool"),
    ([{"name": 5, "unknown_tool": UNKNOWN}],
     "mapped_servers: a list of objects with the keys name, unknown_tool"),
    ([{"name": "docs", "unknown_tool": "mcp__docs__x"}], "mapped server docs: not a managed server"),
    (MAPPED_SERVERS * 2, "mapped_servers: a server is listed twice"),
    ([{"name": "desktop", "unknown_tool": TRANSFER}],
     f"mapped server desktop: its unknown_tool {TRANSFER} is not the tool of an entry of actions "
     "of the server desktop"),
    ([{"name": "desktop", "unknown_tool": CLICK}],
     f"mapped server desktop: its unknown_tool {CLICK} is not the tool of an entry of actions of "
     "the server desktop"),
]


@pytest.mark.parametrize("value,reason", CONFIG_ERRORS)
def test_gate_mapped_configuration_errors(tmp_path, value, reason):
    """config_errors checks the key mapped_servers: its form, a name that is not a
    managed server, a name listed twice, an unknown_tool that is not an entry of that
    server; every call is held with the error. A gate without the check of a name
    listed twice fails it."""
    x = Desk(tmp_path, mapped=value)
    assert x.pre(TRANSFER, "t1", at(0), {"to": "acme"}, server=BANK) == (
        2, held(f"configuration: {reason}"))
    assert x.pre(CLICK, "t2", at(1)) == (2, held(f"configuration: {reason}"))


def test_gate_mapped_only_tools_of_the_server(tmp_path):
    """A hook with the mcp_server of the mapped server whose tool is not a tool of
    that server (a tool that is not MCP, a tool of another managed server) is held
    at pre, and the module is not asked. Wrong gate: classify that takes every
    tool name of a mapped server, as before this check."""
    x = desk(tmp_path)
    for tool, tid in (("Bash", "o1"), (TRANSFER, "o2")):
        code, line = x.pre(tool, tid, at(0), tool_input={"command": "x"} if tool == "Bash" else {"amount": 1})
        assert code == 2 and line == held(f"{tool}: not a tool of the mapped server desktop "
                                          "(its tools are named mcp__desktop__...)")
    assert x.calls("mapped") == []
    assert x.state()["pending"] == {}
