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
    assert dict(x.state(), update=None) == dict(before, update=None)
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


# --- The outcome told by the host module, the permit, effects that were not calls -------

# MAPPER with outcome and permit, each driven by a file of options: "outcome" holds
# {"kind": ...}, "permit" holds {"host": X} or {"raise": true}. Both change what they
# are given, so that a gate that gives them anything but a copy is seen.
TELLER = MAPPER + '''

def outcome(fact, options):
    note(options, "outcome", fact)
    fact["tool_input"]["changed_by_outcome"] = True
    try:
        plan = read(options["outcome"])
    except OSError:
        return None
    kind = plan.get("kind")
    if kind == "raise":
        raise ValueError("the records cannot be read")
    if kind == "not":
        return {"outcome": "not_executed", "why": "the server refused it"}
    if kind in ("executed", "naive"):
        from datetime import datetime
        at = datetime.fromisoformat(plan["at"].replace("Z", "+00:00"))
        return {"outcome": "executed", "at": at if kind == "executed" else at.replace(tzinfo=None)}
    if kind == "other":
        return {"outcome": "maybe"}
    if kind == "exit":
        raise SystemExit(0)
    if kind == "badwhy":
        return {"outcome": "not_executed", "why": 5}
    return None


def permit(call, options):
    note(options, "permit", call)
    call["tool_input"]["changed_by_permit"] = True
    plan = read(options["permit"])
    if plan.get("raise"):
        raise ValueError("no screen")
    if plan.get("set"):
        return {"ids": {1}}
    return plan["host"]
'''


def teller(tmp, permit_file=False, **kw):
    x = Desk(tmp, module=TELLER, **kw)
    x.options["outcome"] = str(tmp / "outcome.json")
    x.options["permit"] = str(tmp / "permit_plan.json")
    (tmp / "permit_plan.json").write_text(json.dumps({"host": {"screen": "S", "effects": []}}))
    if permit_file:
        x.config["permit_file"] = str(tmp / "desk" / "permit.json")
        (tmp / "desk").mkdir()
    x.write_config()
    x.activate()
    return x


def tell(x, **plan):
    (x.tmp / "outcome.json").write_text(json.dumps(plan), encoding="utf-8")


def test_gate_outcome_not_executed_by_the_host_module(tmp_path):
    """A failure of a tool that is not atomic leaves the outcome of the call unknown;
    the gate then asks outcome(fact, options) of the host module, with a copy of
    the call, its decision and the reason, and a call that the module says was not
    executed is recorded as not executed, with the reason of the module: the next
    call is decided, without the operator. The journal has the line unknown and then
    not executed. A gate that does not ask fails it (the next call is held), and so
    do one that records not executed when the module answers None, and one that
    gives the module the input of the record itself."""
    x = teller(tmp_path)
    tell(x)  # None: the module does not know
    x.plan(PAY_AT)
    x.answer({"approved": True})
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.failure(CLICK, "t1", at(2)))
    assert set(x.state()["unknown"]) == {"t1"} and x.state()["not_executed"] == {}
    tell(x, kind="not")
    x.plan(STEP_AT)
    assert x.pre(CLICK, "t2", at(5)) == (0, "")  # asked again at pre, and settled
    st = x.state()
    assert st["unknown"] == {} and st["not_executed"]["t1"]["why"] == (
        "the host module: the server refused it")
    assert st["not_executed"]["t1"]["tool_input"] == POINT  # the copy was changed, not the record
    facts = [c["x"] for c in x.calls("outcome")]
    assert [f["tool_use_id"] for f in facts] == ["t1", "t1"]
    assert facts[0]["why"] == ("PostToolUseFailure of a tool that the configuration does not "
                               "declare atomic") and facts[0]["mapped"] == PAY_AT
    events = [(e["event"], e.get("tool_use_id")) for e in x.log()]
    assert events.index(("unknown", "t1")) < events.index(("not executed", "t1"))


def test_gate_outcome_executed_at_its_time(tmp_path):
    """An interrupted call (PostToolUseFailure with is_interrupt) is unknown; the host
    module says it was executed at a time: a time not earlier than the decision and
    not later than the host clock puts it into the history at that time, and
    executed gets the fact; a time before the decision, one after the host clock, a
    naive datetime, another answer, a why that is not a text and an exception,
    SystemExit included, leave it unknown with a line outcome not taken. A reason that the module is not asked for, a PostToolUse with
    another input, is never settled by it. A gate that takes any time fails it, and
    so do one that takes an answer it does not know and one that asks for an
    unknown call of another input."""
    x = teller(tmp_path)
    x.plan(PAY_AT)
    tid = "t1"
    tell(x, kind="executed", at=at(-1))  # before the decision at at(0)
    assert x.pre(CLICK, tid, at(0)) == (0, "")
    ok(x.failure(CLICK, tid, at(3), is_interrupt=True))
    st = x.state()
    assert set(st["unknown"]) == {tid} and st["unknown"][tid]["why"] == (
        "PostToolUseFailure with is_interrupt")
    for kind, when in (("executed", at(30)), ("naive", at(1)), ("other", None), ("exit", None),
                       ("badwhy", None), ("raise", None)):
        tell(x, kind=kind, at=when)
        code, why = x.pre(CLICK, "tx", at(4))
        assert code == 2 and why.startswith(held(f"the outcome of the call {tid} is unknown")), why
    nots = [e["why"] for e in x.log() if e["event"] == "outcome not taken"]
    assert len(nots) == 7 and "not between the decision and the host clock" in nots[0]
    assert "the host module raised SystemExit" in nots[4]
    assert "the host module raised ValueError: the records cannot be read" == nots[-1]
    tell(x, kind="executed", at=at(1))
    x.plan(STEP_AT)
    assert x.pre(CLICK, "t2", at(5)) == (0, "")
    h = x.history(tid)
    assert h["executed"] == "1794561001" and h["tool_input"] == POINT
    assert [c["x"]["tool_use_id"] for c in x.calls("executed")] == [tid]
    # Another input at PostToolUse: unknown, and the module is not asked.
    ok(x.post(CLICK, "t2", at(6), tool_input={"action": "left_click", "coordinate": [1, 1]}))
    asked = len(x.calls("outcome"))
    tell(x, kind="not")
    code, why = x.pre(CLICK, "t3", at(7))
    assert code == 2 and "the input of PostToolUse differs" in why
    assert len(x.calls("outcome")) == asked


def test_gate_outcome_after_the_time_of_a_pending_call(tmp_path):
    """A pending call without an event within pending_timeout_seconds becomes unknown
    at the next pre, which asks the host module; a module without outcome is never
    asked and the call stays unknown until the operator. A gate that asks only at a
    failure fails it."""
    x = teller(tmp_path)
    x.plan(PAY_AT)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    tell(x, kind="not")
    x.plan(STEP_AT)
    assert x.pre(CLICK, "t2", "2026-11-13T09:30:00Z") == (0, "")
    assert x.state()["not_executed"]["t1"]["why"] == "the host module: the server refused it"
    y = desk(tmp_path / "plain")  # MAPPER: no function outcome
    y.plan(PAY_AT)
    assert y.pre(CLICK, "t1", at(0)) == (0, "")
    ok(y.failure(CLICK, "t1", at(2)))
    code, why = y.pre(CLICK, "t2", at(5))
    assert code == 2 and why.startswith(held("the outcome of the call t1 is unknown"))


def test_gate_writes_the_permit(tmp_path):
    """With permit_file the gate writes the permit of a call that it allows, before
    its pending record: the call, its action, the time of the decision, the mapping
    and under "host" what permit(call, options) of the module gives, from a copy of
    the call. A held call gets none; the permit of a call that is pending stays at a
    second pre (a batch), and goes with the event that gives the call its outcome. A
    permit that the module cannot give (an exception, a value that JSON cannot
    write) holds the call, with no file and no pending record. Without permit_file
    nothing is written and the module is not asked. A PreToolUse that comes again
    for an allowed call is held, the call is unknown, and its permit goes. A gate that
    removes the permit of a pending call fails it, and so do one that lets the
    call go on without its permit and one that keeps the permit of a held call."""
    x = teller(tmp_path, permit_file=True)
    path = Path(x.config["permit_file"])
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    got = json.loads(path.read_text())
    assert got == {"tool_use_id": "t1", "tool_name": CLICK, "tool_input": POINT,
                   "subject": "agent", "action": "step", "decided": "1794561000",
                   "host": {"screen": "S", "effects": []}, "mapped": STEP_AT}
    assert x.state()["pending"]["t1"]["tool_input"] == POINT  # permit got a copy
    code, why = x.pre(CLICK, "t2", at(1))  # a batch: the first call waits for its outcome
    assert code == 2 and "waits for the outcome" in why and path.exists()
    ok(x.post(CLICK, "t1", at(2)))
    assert not path.exists()  # the call has its outcome: its permit goes
    x.answer({"approved": False})
    code, why = x.pre(CLICK, "t3", at(3))
    assert code == 2 and not path.exists()
    x.answer({"approved": True})
    for plan, why in (({"raise": True}, "ValueError: no screen"),
                      ({"set": True}, "a value")):
        (tmp_path / "permit_plan.json").write_text(json.dumps(plan))
        code, got = x.pre(CLICK, "t4", at(4))
        assert code == 2 and got.startswith(held("the permit could not be written")), got
        assert not path.exists() and "t4" not in x.state()["pending"]
    (tmp_path / "permit_plan.json").write_text(json.dumps({"host": None}))
    assert x.pre(CLICK, "t5", at(5)) == (0, "")
    assert json.loads(path.read_text())["host"] is None
    record = x.state()["pending"]["t5"]
    code, why = x.pre(CLICK, "t5", at(6))  # the same call again
    assert code == 2 and "PreToolUse came again" in why and not path.exists()
    st = x.state()
    assert st["pending"] == {} and st["unknown"]["t5"] == dict(
        record, why="PreToolUse came again for a call that was allowed and may be running")
    y = teller(tmp_path / "no_permit")
    assert y.pre(CLICK, "t1", at(0)) == (0, "") and y.calls("permit") == []


BREACH_TERMS = ("agent MUST_NOT pay WHEN NOT approved;\n  agent ON_BREACH NOTIFY owner;\n"
                "  agent MUST_NOT step WHEN NOT approved;\n  agent MUST_NOT act_on_unknown_target;\n"
                "  agent MUST_NOT transfer WHEN NOT approved")


def test_gate_record_effect(tmp_path):
    """gate.py record-effect ID --tool TOOL --input FILE puts an effect that was not
    a call into the history: decided as pre decides a call, at the host clock, with
    the answers of the module for the call with "effect": true and, for a mapped
    server, the mapping of TOOL and FILE; whatever the monitors decide, it is
    executed at that time, and executed gets the fact with "effect": true. Its
    output names the decision and every breach, with its handlers, which the state
    keeps, the journal has, status shows, and a later pre does not count again. It
    is refused, and nothing changes, while a call is pending, unknown or in
    conflict, for an ID that a record has, for a tool that no entry of actions
    has, and with --executed, --not-executed, --drop-mark or --at. A gate that
    records the effect only when the monitors allow it fails it, and so do one
    that keeps a breach of the candidate of a pre (TERM 3, not breached before)
    and one that records a breach twice."""
    x = desk(tmp_path, terms=BREACH_TERMS)
    inp = tmp_path / "effect.json"
    inp.write_text(json.dumps(PAY_AT["tool_input"]))

    def record(tid, now, *more):
        r = x.run(["record-effect", tid, "--tool", PAY, "--input", str(inp), *more], now=now)
        return r.returncode, r.stdout.splitlines(), first(r)

    x.plan(STEP_AT)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    code, out, why = record("e1", at(1))
    assert code == 2 and why == held("the call t1 is pending; an effect is recorded only when "
                                     "no call waits") and out == []
    ok(x.post(CLICK, "t1", at(2)))
    assert record("t1", at(3))[0] == 2
    r = x.run(["record-effect", "e1", "--tool", "mcp__desktop__left_click", "--input", str(inp)],
              now=at(3))
    assert r.returncode == 2 and "not the tool of an entry of actions" in first(r)
    for more in (["--executed"], ["--not-executed"], ["--drop-mark"], ["--at", at(3)]):
        assert record("e1", at(3), *more)[0] == 2, more
    before = x.state()
    assert before["breaches"] == [] and len(before["history"]) == 1
    x.answer({"approved": False})
    code, out, why = record("e1", at(5))
    assert code == 0, why
    assert out == ["recorded e1 agent pay at 2026-11-13T09:10:05Z: held: triel check exit 3: "
                   "BLOCK: monitor TERM 1 blocks the action",
                   "breached TERM 1 MUST_NOT agent pay at 2026-11-13T09:10:05Z: NOTIFY owner"]
    st = x.state()
    e = x.history("e1")
    assert (e["decided"], e["executed"], e["effect"], e["action"]) == (
        "1794561005", "1794561005", True, "pay")
    assert e["mapped"] == {"tool_name": PAY, "tool_input": PAY_AT["tool_input"]}
    answered = [c["x"] for c in x.calls("answers") if c["x"] and c["x"]["tool_use_id"] == "e1"]
    assert answered[0]["effect"] is True and answered[0]["mapped"]["tool_name"] == PAY
    fact = [c["x"] for c in x.calls("executed")][-1]
    assert fact["tool_use_id"] == "e1" and fact["effect"] is True
    assert st["breaches"] == [{"term": 1, "kind": "MUST_NOT", "subject": "agent", "action": "pay",
                               "time": 1794561005, "handlers": ["NOTIFY owner"],
                               "found": "1794561005", "by": "e1"}]
    assert [e for e in x.log() if e["event"] == "breached"][0]["handlers"] == ["NOTIFY owner"]
    status = json.loads(x.run(["status"], now=at(6)).stdout)
    assert status["breaches"] == st["breaches"]
    # A later pre sees the breach in its report and does not record it again; a call
    # it holds is not a breach.
    x.plan(PAY_AT)
    code, why = x.pre(CLICK, "t2", at(8))
    assert code == 2 and "TERM 1" in why
    assert x.state()["breaches"] == st["breaches"]
    x.plan(STEP_AT)
    code, why = x.pre(CLICK, "t3", at(9))
    assert code == 2 and "TERM 3" in why and x.state()["breaches"] == st["breaches"]
    # Refused while a call is unknown, and while one is in conflict.
    x.answer({"approved": True})
    assert x.pre(CLICK, "t4", at(10)) == (0, "")
    ok(x.failure(CLICK, "t4", at(11), is_interrupt=True))
    code, out, why = record("e2", at(12))
    assert code == 2 and why.startswith(held("the call t4 is unknown"))
    assert x.command("resolve", "t4", "--not-executed", now=at(13)) == (0, "")
    ok(x.post(CLICK, "t4", at(14)))  # a late PostToolUse of a call not executed: a conflict
    code, out, why = record("e2", at(15))
    assert code == 2 and why.startswith(held("the call t4 is in conflict")), why


def test_gate_answers_gets_a_copy_of_the_input(tmp_path):
    """answers gets a copy of the call: a module that changes the input of the call
    it is given changes nothing of the pending record, for a mapped call and for a
    call of a managed server that is not mapped. A gate that gives answers the
    input of the hook itself fails it."""
    module = MAPPER.replace('''    note(options, "answers", call)
''', '''    note(options, "answers", call)
    if call is not None:
        call["tool_input"]["changed_by_answers"] = True
        call["mcp_server"]["name"] = "changed"
''')
    x = desk(tmp_path, module=module)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    rec = x.state()["pending"]["t1"]
    assert rec["tool_input"] == POINT
    ok(x.post(CLICK, "t1", at(1)))
    assert x.history("t1")["tool_input"] == POINT and x.state()["conflicts"] == {}
    assert x.pre(TRANSFER, "t2", at(2), tool_input={"to": "acme"}, server=BANK) == (0, "")
    assert x.state()["pending"]["t2"]["tool_input"] == {"to": "acme"}


def test_gate_breach_of_an_effect_is_kept_once(tmp_path):
    """An effect recorded at a host clock with a fraction of a second is decided
    and executed at the whole second below it, so that its act has one time in its
    own report and in the history of a later pre: its breach is kept once. A gate
    that records the effect at the clock itself keeps the breach twice."""
    x = desk(tmp_path, terms=BREACH_TERMS)
    inp = tmp_path / "effect.json"
    inp.write_text(json.dumps(PAY_AT["tool_input"]))
    x.answer({"approved": False})
    r = x.run(["record-effect", "e1", "--tool", PAY, "--input", str(inp)],
              now="2026-11-13T09:10:05.4Z")
    assert r.returncode == 0, r.stderr
    assert r.stdout.splitlines()[0].endswith("at 2026-11-13T09:10:05Z: held: triel check exit 3: "
                                             "BLOCK: monitor TERM 1 blocks the action")
    assert (x.history("e1")["decided"], x.history("e1")["executed"]) == ("1794561005",
                                                                        "1794561005")
    x.answer({"approved": True})
    assert x.pre(CLICK, "t2", "2026-11-13T09:10:08.2Z") == (0, "")
    assert [b["time"] for b in x.state()["breaches"]] == [1794561005]


def test_gate_effect_in_conflict(tmp_path):
    """When executed of the module does not take the fact of an effect, the effect
    is in the history with a conflict: record-effect prints its line and exits 2
    with the reason, and resolve --executed gives the fact again with "effect":
    true. A gate that prints only the line and exits 0 fails it, and so does one
    whose resolve gives the fact without the key."""
    module = MAPPER.replace('''def executed(fact, options):
    note(options, "executed", fact)''', '''def executed(fact, options):
    note(options, "executed", fact)
    import os
    if os.path.exists(options["plan"] + ".refuse"):
        raise ValueError("the ledger was lost")''')
    x = desk(tmp_path, terms=BREACH_TERMS, module=module)
    inp = tmp_path / "effect.json"
    inp.write_text(json.dumps(PAY_AT["tool_input"]))
    refuse = Path(x.options["plan"] + ".refuse")
    refuse.write_text("")
    r = x.run(["record-effect", "e1", "--tool", PAY, "--input", str(inp)], now=at(5))
    assert r.returncode == 2 and r.stdout.startswith("recorded e1 agent pay at ")
    assert first(r) == held("the host module did not take the execution: ValueError: the "
                            "ledger was lost")
    assert "e1" in x.state()["conflicts"]
    refuse.unlink()
    assert x.command("resolve", "e1", "--executed", "--at", at(5), now=at(6)) == (0, "")
    facts = [c["x"] for c in x.calls("executed")]
    assert [f.get("effect") for f in facts] == [True, True] and x.state()["conflicts"] == {}


# --- The answer not executed of executed -------------------------------------------

# TELLER whose executed answers what the file of options["executed"] says:
# {"answer": X} returns X, {"raise": TEXT} raises ValueError(TEXT); without the file
# it returns None, the fact taken.
ANSWERER = TELLER.replace('''def executed(fact, options):
    note(options, "executed", fact)
    if "mapped" in fact:
        fact["mapped"]["tool_input"]["changed_by_executed"] = True
''', '''def executed(fact, options):
    note(options, "executed", fact)
    if "mapped" in fact:
        fact["mapped"]["tool_input"]["changed_by_executed"] = True
    try:
        plan = read(options["executed"])
    except OSError:
        return None
    if "raise" in plan:
        raise ValueError(plan["raise"])
    return plan["answer"]
''')
NOT_EXECUTED = {"outcome": "not_executed", "why": "the application refused it"}
BY_MODULE = "the host module: the application refused it"
SAYS = "the host module says that the call was not executed: the application refused it"
NOT_THE_FORM = ('the answer of executed is not None or {"outcome": "not_executed"} with a "why" '
                'that is a text or none')
OTHER_POINT = {"action": "left_click", "coordinate": [1, 1]}


def answering(tmp, timeout=600):
    """A mandate with the module ANSWERER, every call of the desktop mapped to the
    payment of INV-1."""
    assert "def executed" in ANSWERER and "options[\"executed\"]" in ANSWERER
    x = Desk(tmp, module=ANSWERER)
    x.options["outcome"] = str(tmp / "outcome.json")
    x.options["executed"] = str(tmp / "executed.json")
    x.config["pending_timeout_seconds"] = timeout
    x.write_config()
    x.activate()
    x.plan(PAY_AT)
    return x


def executing(x, plan=None):
    """What executed of ANSWERER answers next: plan, or None without it."""
    p = x.tmp / "executed.json"
    if plan is None:
        if p.exists():
            p.unlink()
    else:
        p.write_text(json.dumps(plan), encoding="utf-8")


def events_of(x, tid):
    return [(e["event"], e.get("why")) for e in x.log() if e.get("tool_use_id") == tid]


def test_gate_executed_not_executed_at_post(tmp_path):
    """executed(fact, options) of the host module may answer {"outcome":
    "not_executed"}, with or without "why": at a PostToolUse with the input of
    PreToolUse of a pending call, and at a late one of a call unknown by the time
    or by a PostToolUseFailure, the call does not enter the history: it is
    recorded as not executed with the keys of its record but why and post_input
    and the reason "the host module: TEXT" (or "...: the call was not executed"),
    the journal has the line not executed and no line executed, there is no
    conflict, and the next call is decided; None takes the fact. It fails on a
    gate that ignores the answer (the call is in the history), on one that
    records a conflict for it, and on one that takes it only for a pending call."""
    keys = {"tool_name", "tool_input", "subject", "action", "decided", "data", "mapped", "why"}
    x = answering(tmp_path / "pending")
    executing(x, {"answer": NOT_EXECUTED})
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.post(CLICK, "t1", at(2)))
    st = x.state()
    assert st["history"] == [] and st["conflicts"] == {} and st["pending"] == {}
    rec = st["not_executed"]["t1"]
    assert set(rec) == keys and rec["why"] == BY_MODULE and rec["tool_input"] == POINT
    assert rec["mapped"] == PAY_AT and rec["decided"] == "1794561000"
    assert events_of(x, "t1") == [("allowed", None), ("not executed", BY_MODULE)]
    for i, plan in enumerate(({"outcome": "not_executed"}, {"outcome": "not_executed", "why": None},
                              {"outcome": "not_executed", "why": ""})):
        tid = f"n{i}"
        executing(x, {"answer": plan})
        assert x.pre(CLICK, tid, at(5 + 2 * i)) == (0, "")  # the next call is decided
        ok(x.post(CLICK, tid, at(6 + 2 * i)))
        assert x.state()["not_executed"][tid]["why"] == "the host module: the call was not executed"
    executing(x)
    assert x.pre(CLICK, "t3", at(20)) == (0, "")
    ok(x.post(CLICK, "t3", at(21)))
    st = x.state()
    assert [h["tool_use_id"] for h in st["history"]] == ["t3"] and st["conflicts"] == {}
    assert ("executed", None) in events_of(x, "t3")
    # A late PostToolUse, with the input of PreToolUse, of a call unknown by the time.
    y = answering(tmp_path / "time", timeout=10)
    assert y.pre(CLICK, "t1", at(0)) == (0, "")
    code, why = y.pre(CLICK, "tx", at(30))
    assert code == 2 and "the outcome of the call t1 is unknown" in why
    executing(y, {"answer": NOT_EXECUTED})
    ok(y.post(CLICK, "t1", at(31)))
    st = y.state()
    assert st["unknown"] == {} and st["history"] == [] and st["conflicts"] == {}
    assert set(st["not_executed"]["t1"]) == keys and st["not_executed"]["t1"]["why"] == BY_MODULE
    assert [e for e in events_of(y, "t1") if e[0] in ("executed", "not executed")] == [
        ("not executed", BY_MODULE)]
    executing(y)
    assert y.pre(CLICK, "t2", at(32)) == (0, "")
    # And of a call unknown by a PostToolUseFailure of a tool that is not atomic.
    z = answering(tmp_path / "failure")
    assert z.pre(CLICK, "t1", at(0)) == (0, "")
    ok(z.failure(CLICK, "t1", at(1)))
    assert "post_input" not in z.state()["unknown"]["t1"]
    executing(z, {"answer": {"outcome": "not_executed"}})
    ok(z.post(CLICK, "t1", at(2)))
    st = z.state()
    assert st["unknown"] == {} and st["history"] == [] and st["conflicts"] == {}
    assert st["not_executed"]["t1"]["why"] == "the host module: the call was not executed"
    assert set(st["not_executed"]["t1"]) == keys
    executing(z)
    assert z.pre(CLICK, "t2", at(3)) == (0, "")


def test_gate_executed_not_executed_elsewhere_is_a_conflict(tmp_path):
    """Everywhere else the answer not executed is a refusal of the fact: the call
    enters the history with the conflict {"why": "the host module says that the
    call was not executed: TEXT"}, without module_only: a late PostToolUse with
    another input (beside the conflict of the input), the PostToolUse with the
    input of PreToolUse of a call that became unknown by a PostToolUse with
    another input or of another tool, resolve --executed of an unknown and of a
    pending call (exit 2 with the reason, and again at a second resolve
    --executed; without a text of the module the reason ends "no reason given")
    and of a call known only by its marks, the outcome executed told by outcome,
    a PostToolUse of a call that the gate did not allow (beside its own reason)
    and record-effect (exit 2). It fails on a gate that takes the answer on every
    path, on one that takes it for every unknown call, on one that takes it for a
    call unknown by a PostToolUse of another tool, on one that takes it at
    resolve --executed of a call known only by its marks, and on one with
    another reason when the module gives no text."""
    def conflict_of(x, tid):
        return x.state()["conflicts"].get(tid)

    def history(x):
        return [h["tool_use_id"] for h in x.state()["history"]]

    # A late PostToolUse with another input, of a call unknown by the time.
    x = answering(tmp_path / "late", timeout=10)
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    assert x.pre(CLICK, "tx", at(30))[0] == 2
    executing(x, {"answer": NOT_EXECUTED})
    ok(x.post(CLICK, "t1", at(31), tool_input=OTHER_POINT))
    assert history(x) == ["t1"] and x.state()["not_executed"] == {}
    assert conflict_of(x, "t1") == {"why": SAYS + "; the late PostToolUse has another input than "
                                    "PreToolUse"}
    # A call that became unknown by a PostToolUse with another input had run.
    x = answering(tmp_path / "ran")
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.post(CLICK, "t1", at(1), tool_input=OTHER_POINT))
    assert "post_input" in x.state()["unknown"]["t1"]
    executing(x, {"answer": NOT_EXECUTED})
    ok(x.post(CLICK, "t1", at(2)))
    assert history(x) == ["t1"] and conflict_of(x, "t1") == {"why": SAYS}
    # So had one that became unknown by a PostToolUse of another tool with its input.
    x = answering(tmp_path / "tool")
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.post(DOUBLE, "t1", at(1)))
    assert "post_input" in x.state()["unknown"]["t1"]
    executing(x, {"answer": NOT_EXECUTED})
    ok(x.post(CLICK, "t1", at(2)))
    assert history(x) == ["t1"] and conflict_of(x, "t1") == {"why": SAYS}
    assert x.state()["not_executed"] == {}
    # resolve --executed of an unknown call and of a pending call.
    for name, event in (("unknown", True), ("pending", False)):
        x = answering(tmp_path / name)
        executing(x, {"answer": NOT_EXECUTED})
        assert x.pre(CLICK, "t1", at(0)) == (0, "")
        if event:
            ok(x.failure(CLICK, "t1", at(2)))
            assert "t1" in x.state()["unknown"]
        for now in (at(3), at(4)):
            assert x.command("resolve", "t1", "--executed", "--at", at(1), now=now) == (
                2, held(SAYS))
            assert history(x) == ["t1"] and conflict_of(x, "t1") == {"why": SAYS}
    # Without a text of the module: no reason given (a pending call, then its conflict).
    x = answering(tmp_path / "no_reason")
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    none = "the host module says that the call was not executed: no reason given"
    for i, answer in enumerate(({"outcome": "not_executed"}, {"outcome": "not_executed", "why": None},
                                {"outcome": "not_executed", "why": ""})):
        executing(x, {"answer": answer})
        assert x.command("resolve", "t1", "--executed", "--at", at(1), now=at(3 + i)) == (
            2, held(none))
        assert history(x) == ["t1"] and conflict_of(x, "t1") == {"why": none}
    # resolve --executed of a call known only by the mark of its PostToolUse.
    x = answering(tmp_path / "mark")
    (x.state_dir / "state.json.tmp").mkdir()
    r = x.post(CLICK, "t9", at(1))
    assert r.returncode == 2 and first(r).startswith(NOT_RECORDED), r.stderr
    (x.state_dir / "state.json.tmp").rmdir()
    assert (x.state_dir / "unrecorded" / f"{sha('t9')}.post").exists() and history(x) == []
    executing(x, {"answer": NOT_EXECUTED})
    for now in (at(2), at(3)):
        assert x.command("resolve", "t9", "--executed", "--at", at(1), now=now) == (2, held(SAYS))
        assert history(x) == ["t9"] and conflict_of(x, "t9") == {"why": SAYS}
        assert x.state()["not_executed"] == {}
    # The outcome executed told by outcome.
    x = answering(tmp_path / "told")
    executing(x, {"answer": NOT_EXECUTED})
    tell(x, kind="executed", at=at(1))
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.failure(CLICK, "t1", at(2), is_interrupt=True))
    assert history(x) == ["t1"] and conflict_of(x, "t1") == {"why": SAYS}
    # A PostToolUse of a call that the gate did not allow.
    x = answering(tmp_path / "stray")
    executing(x, {"answer": NOT_EXECUTED})
    ok(x.post(CLICK, "tz", at(1)))
    assert history(x) == ["tz"] and conflict_of(x, "tz") == {
        "why": SAYS + "; PostToolUse came for a call the gate did not allow"}
    # record-effect.
    x = answering(tmp_path / "effect")
    executing(x, {"answer": NOT_EXECUTED})
    inp = tmp_path / "effect.json"
    inp.write_text(json.dumps(PAY_AT["tool_input"]))
    r = x.run(["record-effect", "e1", "--tool", PAY, "--input", str(inp)], now=at(1))
    assert r.returncode == 2 and first(r) == held(SAYS)
    assert history(x) == ["e1"] and conflict_of(x, "e1") == {"why": SAYS}


def test_gate_executed_bad_answer_is_a_conflict(tmp_path):
    """Any answer of executed but None and {"outcome": "not_executed"} with a "why"
    that is a text the journal can write or none is a refusal of the fact, as an
    exception is: at a PostToolUse with the input of PreToolUse the call enters the
    history with the conflict {"why": REASON, "module_only": true}, REASON the
    form of the answer for an answer and "the host module did not take the
    execution: TYPE: TEXT" for an exception. It fails on a gate that takes any
    answer as the fact taken."""
    x = answering(tmp_path)
    answers = [True, "not_executed", {"outcome": "executed"}, {"outcome": "maybe"},
               {"outcome": "not_executed", "why": "x", "more": 1},
               {"outcome": "not_executed", "why": 5}, {"outcome": "not_executed", "why": "\ud800"},
               {"why": "x"}, [], 0]
    for i, answer in enumerate(answers):
        tid = f"t{i}"
        executing(x, {"answer": answer})
        assert x.pre(CLICK, tid, at(4 * i)) == (0, ""), answer
        ok(x.post(CLICK, tid, at(4 * i + 1)))
        st = x.state()
        assert tid in [h["tool_use_id"] for h in st["history"]] and tid not in st["not_executed"]
        assert st["conflicts"] == {tid: {"why": NOT_THE_FORM, "module_only": True}}, answer
        executing(x)
        assert x.command("resolve", tid, "--executed", "--at", at(4 * i + 1),
                         now=at(4 * i + 2)) == (0, "")
    executing(x, {"raise": "the records cannot be read"})
    assert x.pre(CLICK, "tr", at(60)) == (0, "")
    ok(x.post(CLICK, "tr", at(61)))
    assert x.state()["conflicts"] == {"tr": {
        "why": "the host module did not take the execution: ValueError: the records cannot be "
               "read", "module_only": True}}


def test_gate_resolve_of_a_conflict_not_executed(tmp_path):
    """resolve ID --executed --at TIME of a conflict that only the refusal of the
    module made at a PostToolUse with the input of PreToolUse ({"why",
    "module_only": true}) gives the fact again, and the answer not executed takes
    the call out of the history: it is recorded as not executed with the keys of
    its entry and the reason "the host module: TEXT", the conflict ends, resolve
    prints "not executed ID: REASON" and exits 0, the journal has not executed and
    no resolved conflict, and the next call is decided. For a conflict with a
    second reason (a PostToolUse of a call recorded as not executed, or a second
    PostToolUse that joins a conflict of the module alone, which then loses
    module_only), for one that resolve made, and for an effect that was not a
    call, the answer is a refusal:
    exit 2, the call and the conflict stay. resolve --not-executed of a conflict
    asks the module: None and a refusal keep the call and the conflict (exit 2),
    not executed takes it out with the reason "resolve --not-executed; the host
    module: TEXT"; for an effect it is refused. It fails on a gate that keeps the
    call in the history, on one that ends any conflict on the answer, on one that
    ends the conflict of an effect, on one whose --not-executed of a conflict does
    not ask the module, on one that marks module_only on the conflicts of
    resolve, and on one that keeps module_only when a second reason joins."""
    keys = {"tool_name", "tool_input", "subject", "action", "decided", "data", "mapped", "why"}
    x = answering(tmp_path / "module")
    executing(x, {"raise": "the records cannot be read"})
    assert x.pre(CLICK, "t1", at(0)) == (0, "")
    ok(x.post(CLICK, "t1", at(2)))
    assert x.state()["conflicts"]["t1"]["module_only"] is True
    entry = x.history("t1")
    executing(x, {"answer": NOT_EXECUTED})
    r = x.run(["resolve", "t1", "--executed", "--at", at(1)], now=at(4))
    assert r.returncode == 0 and r.stdout == f"not executed t1: {BY_MODULE}\n", r.stderr
    st = x.state()
    assert st["history"] == [] and st["conflicts"] == {}
    rec = st["not_executed"]["t1"]
    assert set(rec) == keys and rec["why"] == BY_MODULE
    assert {k: rec[k] for k in keys - {"why"}} == {k: entry[k] for k in keys - {"why"}}
    assert events_of(x, "t1")[-1] == ("not executed", BY_MODULE)
    assert "resolved conflict" not in [e[0] for e in events_of(x, "t1")]
    facts = [c["x"] for c in x.calls("executed") if c["x"]["tool_use_id"] == "t1"]
    assert len(facts) == 2 and facts[1]["tool_input"] == POINT
    executing(x)
    assert x.pre(CLICK, "t2", at(5)) == (0, "")
    ok(x.post(CLICK, "t2", at(6)))
    # A second reason joins a conflict of the module alone: no longer the module's alone.
    w = answering(tmp_path / "second")
    executing(w, {"raise": "the records cannot be read"})
    assert w.pre(CLICK, "t1", at(0)) == (0, "")
    ok(w.post(CLICK, "t1", at(2)))
    why = "the host module did not take the execution: ValueError: the records cannot be read"
    assert w.state()["conflicts"]["t1"] == {"why": why, "module_only": True}
    ok(w.post(CLICK, "t1", at(3)))
    assert w.state()["conflicts"]["t1"] == {
        "why": why + "; a PostToolUse came for a call already in the history"}
    executing(w, {"answer": NOT_EXECUTED})
    r = w.run(["resolve", "t1", "--executed", "--at", at(2)], now=at(4))
    assert r.returncode == 2 and [s.strip() for s in r.stderr.splitlines()[:2]] == [
        held(SAYS), "the conflict on the call t1 stays"], r.stderr
    assert [h["tool_use_id"] for h in w.state()["history"]] == ["t1"]
    assert "t1" in w.state()["conflicts"] and w.state()["not_executed"] == {}
    # A conflict with a second reason: the event said that the call ran.
    y = answering(tmp_path / "joined")
    executing(y, {"answer": NOT_EXECUTED})
    assert y.pre(CLICK, "t1", at(0)) == (0, "")
    ok(y.post(CLICK, "t1", at(2)))
    ok(y.post(CLICK, "t1", at(3)))
    assert y.state()["conflicts"]["t1"] == {
        "why": SAYS + "; PostToolUse came for a call recorded as not executed"}
    for now in (at(4), at(5)):
        r = y.run(["resolve", "t1", "--executed", "--at", at(2)], now=now)
        assert r.returncode == 2 and [s.strip() for s in r.stderr.splitlines()[:2]] == [
            held(SAYS), "the conflict on the call t1 stays"], r.stderr
        assert [h["tool_use_id"] for h in y.state()["history"]] == ["t1"]
        assert "t1" in y.state()["conflicts"] and "t1" not in y.state()["not_executed"]
    stays = "the conflict on the call t1 stays; end it with gate.py resolve t1 --executed --at TIME"
    executing(y)
    r = y.run(["resolve", "t1", "--not-executed"], now=at(6))
    assert r.returncode == 2 and [s.strip() for s in r.stderr.splitlines()[:2]] == [
        held("the host module took the fact of the call t1: it was executed"), stays]
    executing(y, {"answer": True})
    r = y.run(["resolve", "t1", "--not-executed"], now=at(7))
    assert r.returncode == 2 and [s.strip() for s in r.stderr.splitlines()[:2]] == [held(NOT_THE_FORM), stays]
    assert "t1" in y.state()["conflicts"] and len(y.state()["history"]) == 1
    executing(y, {"answer": NOT_EXECUTED})
    r = y.run(["resolve", "t1", "--not-executed"], now=at(8))
    reason = "resolve --not-executed; " + BY_MODULE
    assert r.returncode == 0 and r.stdout == f"not executed t1: {reason}\n", r.stderr
    st = y.state()
    assert st["history"] == [] and st["conflicts"] == {}
    assert st["not_executed"]["t1"]["why"] == reason and set(st["not_executed"]["t1"]) == keys
    assert events_of(y, "t1")[-1] == ("not executed", reason)
    # A conflict that resolve made: the operator said that the call ran.
    z = answering(tmp_path / "resolve")
    executing(z, {"raise": "no ledger"})
    assert z.pre(CLICK, "t1", at(0)) == (0, "")
    assert z.command("resolve", "t1", "--executed", "--at", at(1), now=at(2))[0] == 2
    assert z.state()["conflicts"]["t1"] == {
        "why": "the host module did not take the execution: ValueError: no ledger"}
    executing(z, {"answer": NOT_EXECUTED})
    assert z.command("resolve", "t1", "--executed", "--at", at(1), now=at(3)) == (2, held(SAYS))
    assert "t1" in z.state()["conflicts"] and len(z.state()["history"]) == 1
    # An effect that was not a call.
    e = answering(tmp_path / "effect")
    executing(e, {"raise": "no ledger"})
    inp = tmp_path / "effect.json"
    inp.write_text(json.dumps(PAY_AT["tool_input"]))
    r = e.run(["record-effect", "e1", "--tool", PAY, "--input", str(inp)], now=at(1))
    assert r.returncode == 2 and e.state()["conflicts"]["e1"] == {
        "why": "the host module did not take the execution: ValueError: no ledger"}
    executing(e, {"answer": NOT_EXECUTED})
    assert e.command("resolve", "e1", "--executed", "--at", at(1), now=at(2)) == (2, held(SAYS))
    code, why = e.command("resolve", "e1", "--not-executed", now=at(3))
    assert code == 2 and why == held("the call e1 is in the history as executed; end the "
                                     "conflict with --executed --at TIME")
    st = e.state()
    assert [h["tool_use_id"] for h in st["history"]] == ["e1"] and "e1" in st["conflicts"]
    assert st["not_executed"] == {}
