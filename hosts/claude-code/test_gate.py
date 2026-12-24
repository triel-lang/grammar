"""Tests of the TRIEL gate for Claude Code (gate.py and the files of this folder).

Run from the root of the repository, once the evaluator is built
(evaluator/README.md):

    python3 -m pytest -q hosts/claude-code/test_gate.py

Each test runs gate.py as Claude Code runs a hook: a program with the JSON
input of the hook on standard input, and the exit code and the first line of
standard error as the result. The host clock is the argument --now; nothing
waits. The specifications, the configuration, the data of the host and the
state of the mandate are in tmp_path. Neither the MCP SDK nor Claude Code is
used here; the runs in Claude Code are described in README.md.

The test does not skip: without the evaluator it fails.

Many docstrings end with a sentence such as "A module that writes hexadecimal
escapes in uppercase fails it.": it says what a host module, a gate or a writer
would have to do wrong for the test to fail, and so what fault the test is there
to catch. Such faulty variants were written to check the tests while they were
made; they are not kept in the repository.
"""
import ast
import hashlib
import json
import math
import os
import re
import shutil
import subprocess
import sys
import time
from datetime import datetime, timedelta, timezone
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
GATE = str(HERE / "gate.py")
sys.path.insert(0, str(REPO / "parser"))
sys.path.insert(0, str(HERE))
from triel_eval import default_evaluator  # noqa: E402

import gate  # noqa: E402
import triel_host  # noqa: E402

ACT = "2026-11-13T09:00:00Z"
PAY, CONVERT, INSPECT, REPORT = ("mcp__payments__pay", "mcp__payments__convert",
                                 "mcp__payments__inspect", "mcp__payments__report")
MANAGED = ("payments", "managed")
ACTIONS = [
    {"server": "payments", "tool_name": PAY, "subject": "agent", "action": "pay", "atomic": True},
    {"server": "payments", "tool_name": CONVERT, "subject": "agent", "action": "convert",
     "atomic": False},
    {"server": "payments", "tool_name": INSPECT, "subject": "agent", "action": "inspect",
     "atomic": True},
    {"server": "payments", "tool_name": REPORT, "subject": "agent", "action": "report",
     "atomic": True}]
ALLOWED = [{"server": "docs", "source": "managed", "tool_name": "mcp__docs__search"}]

# A host module whose answers are written by the test: a reading is
# {"reading": [VALUE, TIME]}, "NO_NEW_READING" is that, any other JSON is a value.
SCRIPTED = '''
import json
from decimal import Decimal
from triel_host import NO_NEW_READING, Reading


def answers(call, now, factors, options):
    a = json.loads(open(options["answers"], encoding="utf-8").read(), parse_float=Decimal)
    out = {}
    for k, v in a.items():
        if isinstance(v, dict) and set(v) == {"reading"}:
            out[k] = Reading(*v["reading"])
        elif v == "NO_NEW_READING":
            out[k] = NO_NEW_READING
        else:
            out[k] = v
    return out


def executed(fact, options):
    with open(options["facts"], "a", encoding="utf-8") as f:
        f.write(json.dumps(fact, default=str) + "\\n")
'''


@pytest.fixture(scope="session", autouse=True)
def evaluator():
    exe = default_evaluator()
    assert os.path.isfile(exe) and os.access(exe, os.X_OK), \
        f"no evaluator at {exe}: build it first (evaluator/README.md); this test does not skip"
    return exe


def spec_text(terms, factors, name="gate_case"):
    return (f"SPECIFICATION {name} VERSION 1.0.0\n\nSUBJECTS {{\n  owner : PARTY,\n"
            f"  agent : SYSTEM,\n  supplier : PARTY\n}}\n\nTERMS {{\n  {terms}\n}}\n\n"
            f"FACTORS {{\n  {factors}\n}}\n\nINVARIANTS {{\n  i : SAFETY : ALWAYS(true)\n}}\n")


APPROVAL_SPEC = ("agent MUST_NOT pay WHEN NOT approved;\n  agent MUST_NOT convert WHEN NOT approved",
                 "approved : Boolean METADATA")
COUNTER_SPEC = ("agent MUST_NOT pay WHEN paid >= 1", "paid : Integer METADATA")
ACTIVATIONS = {}  # the state after the activation, by everything that makes it


class Mandate:
    """A mandate in tmp_path, with the gate configured as in config.example.json."""

    def __init__(self, tmp, terms=APPROVAL_SPEC[0], factors=APPROVAL_SPEC[1], host="example",
                 data=None, answers=None, config=None, repo=REPO):
        self.tmp = tmp
        tmp.mkdir(parents=True, exist_ok=True)
        self.spec = tmp / "mandate.triel"
        self.spec.write_text(spec_text(terms, factors), encoding="utf-8")
        self.state_dir = tmp / "state"
        if host == "example":
            module = HERE / "host_example.py"
            options = {"data_file": str(tmp / "host_data.json"), "approval": "approved",
                       "counters": {"paid": "pay"}}
            self.set_data(data or {})
        else:
            module = tmp / "scripted_host.py"
            module.write_text(SCRIPTED, encoding="utf-8")
            options = {"answers": str(tmp / "answers.json"), "facts": str(tmp / "facts.jsonl")}
            self.answer(answers or {})
        self.config = {
            "repo": str(repo), "evaluator": default_evaluator(), "spec": str(self.spec),
            "state_dir": str(self.state_dir), "host_module": str(module), "host_options": options,
            "check_timeout_seconds": 60, "pending_timeout_seconds": 600,
            "execution_delay_flag_seconds": 5, "managed_servers": [
                {"name": "payments", "source": "managed"}],
            "allowed_tools": ALLOWED, "actions": ACTIONS}
        self.config.update(config or {})
        self.config_path = tmp / "gate.json"
        self.write_config()
        self.n = 0

    def write_config(self):
        self.config_path.write_text(json.dumps(self.config, indent=1), encoding="utf-8")

    def set_data(self, data):
        (self.tmp / "host_data.json").write_text(json.dumps(data), encoding="utf-8")

    def data(self):
        return json.loads((self.tmp / "host_data.json").read_text(encoding="utf-8"))

    def answer(self, answers):
        (self.tmp / "answers.json").write_text(json.dumps(answers), encoding="utf-8")

    def facts(self):
        p = self.tmp / "facts.jsonl"
        return [json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []

    def run(self, args, stdin="", env=None, now=None):
        cmd = [sys.executable, "-I", GATE] + args + ["--config", str(self.config_path)]
        if now is not None:
            cmd += ["--now", now]
        return subprocess.run(cmd, input=stdin, capture_output=True, text=True, encoding="utf-8",
                              env=env, cwd=self.tmp)

    def activate(self, now=ACT):
        """gate.py activate; the state after an activation with the same
        specification, configuration of the host and data is copied, not computed again."""
        key = (self.spec.read_text(), json.dumps(self.config["host_options"].get("approval")),
               json.dumps([self.config.get(k) for k in ("actions", "mapped_servers", "managed_servers")]),
               (self.tmp / ("host_data.json" if (self.tmp / "host_data.json").exists()
                            else "answers.json")).read_text(), now, self.config["repo"])
        if key in ACTIVATIONS:
            self.state_dir.mkdir()
            (self.state_dir / "state.json").write_text(ACTIVATIONS[key])
            self.state_dir.with_name(self.state_dir.name + ".last").mkdir()
            (self.state_dir.with_name(self.state_dir.name + ".last") / "state.json").write_text(ACTIVATIONS[key])
            return
        r = self.run(["activate"], now=now)
        assert r.returncode == 0, r.stderr
        ACTIVATIONS[key] = (self.state_dir / "state.json").read_text()

    def hook(self, command, event, tool, tid, now, tool_input=None, server=MANAGED, env=None,
             **extra):
        payload = {"session_id": "s", "transcript_path": "/dev/null", "cwd": str(self.tmp),
                   "permission_mode": "default", "hook_event_name": event, "tool_name": tool,
                   "tool_input": {} if tool_input is None else tool_input, "tool_use_id": tid}
        if server is not None:
            payload["mcp_server"] = {"name": server[0], "source": server[1]}
        payload.update(extra)
        r = self.run([command], stdin=json.dumps(payload), env=env, now=now)
        return r

    def pre(self, tool, tid, now, tool_input=None, **kw):
        r = self.hook("pre", "PreToolUse", tool, tid, now, tool_input, **kw)
        if r.returncode == 0:
            assert r.stdout == "" and r.stderr == "", (r.stdout, r.stderr)
        return r.returncode, first(r)

    def post(self, tool, tid, now, tool_input=None, duration_ms=5, **kw):
        extra = {"tool_response": {"ok": True}}
        if duration_ms is not None:
            extra["duration_ms"] = duration_ms
        r = self.hook("post", "PostToolUse", tool, tid, now, tool_input, **extra, **kw)
        assert r.returncode == 0, r.stderr
        return r

    def failure(self, tool, tid, now, tool_input=None, **extra):
        r = self.hook("failure", "PostToolUseFailure", tool, tid, now, tool_input,
                      error="Error: failed", **extra)
        assert r.returncode == 0, r.stderr
        return r

    def command(self, *args, now):
        r = self.run(list(args), now=now)
        return r.returncode, first(r)

    def state(self):
        return json.loads((self.state_dir / "state.json").read_text(encoding="utf-8"))

    def log(self):
        p = self.state_dir / "log.jsonl"
        return [json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []


def first(r):
    return (r.stderr.splitlines() or [""])[0]


HELD = "TRIEL gate: held: "


def held(reason):
    return HELD + reason


@pytest.fixture
def m(tmp_path):
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": {"to": "acme"}}]})
    x.activate()
    return x


# --- Requirement 3: a silent 0 only when everything agrees ------------------------

def test_allowed_exit_0_without_output_and_held_exit_2(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    st = m.state()
    assert list(st["pending"]) == ["t1"] and st["pending"]["t1"]["tool_input"] == {"to": "acme"}
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    code, line = m.pre(PAY, "t2", "2026-11-13T09:20:00Z", {"to": "bob"})
    assert (code, line) == (2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))


def test_no_decision_for_an_action_named_only_in_an_obligation(tmp_path):
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN NOT approved;\n  agent MUST report",
                factors="approved : Boolean METADATA")
    x.activate()
    code, line = x.pre(REPORT, "t1", "2026-11-13T09:10:00Z")
    assert (code, line) == (2, held("triel check exit 5: NO DECISION: no monitor decides this action"))


def test_a_monitor_with_arguments_does_not_decide(tmp_path):
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN NOT approved;\n"
                                "  agent MUST_NOT pay(supplier) WHEN NOT approved",
                factors="approved : Boolean METADATA",
                data={"approvals": [{"action": "pay", "tool_input": {}}]})
    x.activate()
    code, line = x.pre(PAY, "t1", "2026-11-13T09:10:00Z")
    assert (code, line) == (2, held("monitor TERM 2 did not decide on the action: arguments not "
                                    "matched (its action is pay(supplier))"))


def test_a_prohibition_inside_a_composite_term_holds_on_exit_0(tmp_path):
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN NOT approved;\n"
                                "  agent MUST inspect THEN agent MUST_NOT pay",
                factors="approved : Boolean METADATA",
                data={"approvals": [{"action": "pay", "tool_input": {}}]})
    x.activate()
    code, line = x.pre(PAY, "t1", "2026-11-13T09:10:00Z")
    assert (code, line) == (2, held("the action is named in a prohibition inside the composite term "
                                    "TERM 2, which no monitor decides"))


def test_trace_rejected_when_the_host_clock_goes_back(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})[0] == 0
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    code, line = m.pre(CONVERT, "t2", "2026-11-13T09:05:00Z")
    assert code == 2 and line.startswith(held("triel check exit 4: the evaluator rejects the trace"))
    assert "TIME ORDER REJECTED" in line


def test_the_check_fails_exit_1(m):
    m.config["evaluator"] = str(m.tmp / "no-such-evaluator")
    m.write_config()
    code, line = m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})
    assert code == 2 and line.startswith(held("triel check exit 1: the check itself failed: "))
    assert "cannot run the evaluator" in line


def test_rejected_specification_exit_2_of_actions(m):
    m.spec.write_text(spec_text("agent MUST_NOT pay WHEN NOT approved;\n"
                                "  agent ON_BREACH TERMINATE", "approved : Boolean METADATA"))
    code, line = m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})
    assert (code, line) == (2, held("triel_to_core.py --actions exit 2: the translator rejects "
                                    "the specification"))
    assert m.state()["pending"] == {}


def stub_evaluator(tmp, body):
    f = tmp / "stub-evaluator"
    f.write_text("#!/bin/sh\ncat > /dev/null\n" + body + "\n", encoding="utf-8")
    f.chmod(0o755)
    return str(f)


def test_the_check_does_not_answer_in_time(m):
    m.config["evaluator"] = stub_evaluator(m.tmp, "sleep 300")
    m.config["check_timeout_seconds"] = 15
    m.write_config()
    code, line = m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})
    assert (code, line) == (2, held("the check did not answer within 15 s"))


def fake_repo(tmp, triel_py):
    """A copy of parser/ whose triel.py is replaced, for reports that triel check never prints."""
    root = tmp / "fake"
    (root / "parser").mkdir(parents=True)
    for f in ("triel_host.py", "triel_to_core.py", "triel.lark", "triel_eval.py", "hidden_characters.txt"):
        shutil.copy(REPO / "parser" / f, root / "parser" / f)
    (root / "parser" / "triel.py").write_text(triel_py, encoding="utf-8")
    return root


@pytest.mark.parametrize("output,reason", [
    ("print('not JSON')", "triel check exit 0, but its report cannot be read"),
    ("pass", "triel check exit 0, but it printed no report")])
def test_a_report_that_cannot_be_read_on_exit_0(tmp_path, output, reason):
    repo = fake_repo(tmp_path, f"import sys\n{output}\nsys.exit(0)\n")
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": {}}]},
                config={"repo": str(repo)})
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (2, held(reason))


def test_an_exception_of_the_gate_holds(m):
    (m.state_dir / "state.json").write_text("{not json")
    code, line = m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})
    assert code == 2 and line.startswith(held("the gate failed: JSONDecodeError"))


def test_an_import_error_holds(tmp_path):
    empty = tmp_path / "empty"
    (empty / "parser").mkdir(parents=True)
    x = Mandate(tmp_path, config={"repo": str(empty)})
    code, line = x.pre(PAY, "t1", "2026-11-13T09:10:00Z")
    assert (code, line) == (2, held("the gate failed: ModuleNotFoundError: No module named "
                                    "'triel_host'"))


def test_the_imports_are_inside_the_handler():
    """Only sys is imported at the top level of gate.py; main catches every exception."""
    tree = ast.parse((HERE / "gate.py").read_text(encoding="utf-8"))
    tops = [n for n in tree.body if isinstance(n, (ast.Import, ast.ImportFrom))]
    assert [a.name for n in tops for a in n.names] == ["sys"]
    assert all(isinstance(n, (ast.Import, ast.FunctionDef, ast.ClassDef, ast.Assign, ast.If, ast.Expr))
               for n in tree.body)
    main = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == "main")
    handlers = [h for t in main.body if isinstance(t, ast.Try) for h in t.handlers]
    assert any(isinstance(h.type, ast.Name) and h.type.id == "BaseException" for h in handlers)


# --- Requirement 9: tools and servers ------------------------------------------------

@pytest.mark.parametrize("tool,server,reason", [
    ("mcp__payments__refund", MANAGED,
     "tool not mapped to an action: mcp__payments__refund of the managed server payments"),
    (PAY, ("payments", "project"), "mcp__payments__pay: the server payments has the source project, "
                                   "not the source managed of the managed server"),
    ("mcp__shop__pay", ("shop", "managed"),
     "tool not allowed: mcp__shop__pay of the server shop, which is neither a managed server nor a "
     "server with allowed tools"),
    ("mcp__docs__delete", ("docs", "managed"),
     "tool not allowed: mcp__docs__delete is not in the allowed tools of the server docs"),
    ("mcp__docs__search", ("docs", "user"),
     "tool not allowed: mcp__docs__search: the server docs has the source user, not the source of "
     "the allowed server"),
    (PAY, None, "mcp__payments__pay: the input of the hook has no mcp_server (Claude Code gives it "
                "from version 2.1.274)")])
def test_tools_held_by_their_server(m, tool, server, reason):
    assert m.pre(tool, "t1", "2026-11-13T09:10:00Z", server=server) == (2, held(reason))


def test_an_allowed_tool_passes_with_a_line_in_the_journal(m):
    assert m.pre("mcp__docs__search", "t1", "2026-11-13T09:10:00Z", server=("docs", "managed")) == (
        0, "")
    assert m.log()[-1]["event"] == "allowed tool"
    assert m.state()["pending"] == {}


@pytest.mark.parametrize("change,reason", [
    ({"allowed_tools": [{"server": "payments", "source": "managed", "tool_name": "mcp__payments__x"}]},
     "configuration: allowed tool mcp__payments__x: the server payments has the name of a managed "
     "server"),
    ({"actions": ACTIONS + [{"server": "docs", "tool_name": "mcp__docs__search", "subject": "agent",
                             "action": "search", "atomic": True}]},
     "configuration: actions: mcp__docs__search is a tool of the allowed server docs, not of a "
     "managed server"),
    ({"actions": ACTIONS + [{"server": "payments", "tool_name": "Bash", "subject": "agent",
                             "action": "pay", "atomic": True}]},
     "configuration: actions: Bash is not an MCP tool"),
    ({"allowed_tools": [{"server": "docs", "source": "project", "tool_name": "mcp__docs__search"}]},
     "configuration: allowed tool mcp__docs__search: the source project of the server docs is not a "
     "scope of managed configuration (managed, enterprise); the agent may be able to write it"),
    ({"managed_servers": [{"name": "payments", "source": "user"}]},
     "configuration: managed server payments: the source user is not a scope of managed "
     "configuration (managed, enterprise); the agent may be able to write it"),
    ({"spec": "mandate.triel"}, "configuration: spec: the path 'mandate.triel' is not absolute")])
def test_a_configuration_that_is_refused_holds_everything(m, change, reason):
    m.config.update(change)
    m.write_config()
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (2, held(reason))
    assert m.pre("mcp__docs__search", "t2", "2026-11-13T09:10:00Z", server=("docs", "managed")) == (
        2, held(reason))


# --- Requirements 5 and 6: the outcome of a call, one decision at a time ------------

def test_a_pending_call_holds_the_next(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})[0] == 0
    assert m.pre(CONVERT, "t2", "2026-11-13T09:10:02Z") == (
        2, held("waits for the outcome of the previous action, the call t1"))
    assert list(m.state()["pending"]) == ["t1"]


# A second PreToolUse of a call that was allowed and has no outcome yet: another hook deferred
# the call and the session was resumed, and then the client was stopped while the call ran, and
# the session was resumed once more; or two windows have the session.
AGAIN = "PreToolUse came again for a call that was allowed and may be running"
ONE, TWO = {"to": "acme", "amount": "1"}, {"to": "acme", "amount": "2"}
ONE_A_DAY = ("agent MUST_NOT pay WHEN NOT approved;\n  agent MUST_NOT pay WHEN n >= 1",
             "approved : Boolean METADATA\n}\n\nDERIVED {\n  n := COUNT ON agent pay WITHIN 1 DAY")
OVER = (2, held("triel check exit 3: BLOCK: monitor TERM 2 blocks the action"))


def again_line(tid):
    return held(f"the outcome of the call {tid} is unknown ({AGAIN}); every action is held until the "
                f"operator runs gate.py resolve {tid}")


def allowed_and_again(tmp_path, tool_input=ONE, module=""):
    """ONE and TWO are approved, the call t1 is allowed on ONE, and a second later its
    PreToolUse comes again with tool_input: held, and so is every other call."""
    x = Mandate(tmp_path, terms=ONE_A_DAY[0], factors=ONE_A_DAY[1], data={
        "approvals": [{"action": "pay", "tool_input": i} for i in (ONE, TWO)]})
    if module:
        f = tmp_path / "host.py"
        f.write_text((HERE / "host_example.py").read_text(encoding="utf-8") + module, encoding="utf-8")
        x.config["host_module"] = str(f)
        x.write_config()
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z", ONE) == (0, "")
    assert x.pre(PAY, "t1", "2026-11-13T09:10:01Z", tool_input) == (2, again_line("t1"))
    st = x.state()
    assert st["pending"] == {} and list(st["unknown"]) == ["t1"]
    assert (st["unknown"]["t1"]["tool_input"], st["unknown"]["t1"]["why"]) == (ONE, AGAIN)
    assert st["unknown"]["t1"]["decided"] == triel_host.exact(triel_host.seconds("2026-11-13T09:10:00Z"))
    lines = x.log()[-2:]
    assert [(y["event"], y["tool_use_id"]) for y in lines] == [("unknown", "t1"), ("held", "t1")]
    assert lines[0]["why"] == AGAIN
    return x


@pytest.mark.parametrize("tool_input", [ONE, TWO, {"to": "mallory", "amount": "1"}],
                         ids=["the same input", "another approved input", "an input that is refused"])
def test_a_second_pre_of_an_allowed_call_holds_every_action(tmp_path, tool_input):
    """The first request may be running, or have run: the payment that is approved beside it, the
    same payment under a new ID and the call itself are held until the operator resolves it.
    Executed, it is in the history once, with the input of the first request, and the limit of one
    payment a day counts it. A gate that decides the second request anew allows the payment
    twice, and one that takes the record away when it refuses the second request forgets the
    first payment."""
    x = allowed_and_again(tmp_path, tool_input)
    for tid, i in (("t2", TWO), ("t3", ONE), ("t1", ONE)):
        assert x.pre(PAY, tid, "2026-11-13T09:10:02Z", i) == (2, again_line("t1"))
    assert x.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:00Z") == (0, "")
    st = x.state()
    assert [(y["tool_use_id"], y["tool_input"]) for y in st["history"]] == [("t1", ONE)]
    assert st["unknown"] == st["conflicts"] == {} and "two_inputs" not in st["history"][0]
    assert x.data()["approvals"] == [{"action": "pay", "tool_input": TWO}]
    assert x.pre(PAY, "t2", "2026-11-13T09:12:00Z", TWO) == OVER
    assert x.pre(PAY, "t1", "2026-11-13T09:12:00Z", ONE) == (2, held(OUTCOME))


def test_a_second_pre_of_another_tool_keeps_the_record_and_holds(tmp_path):
    """The second request comes under the same tool_use_id for another tool: held as with the
    same one, and the record of the first request stays. A gate that compares the tools, and
    decides the second request anew, forgets a payment that may be running."""
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": ONE},
                                              {"action": "convert", "tool_input": TWO}]})
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z", ONE) == (0, "")
    record = x.state()["pending"]["t1"]
    assert x.pre(CONVERT, "t1", "2026-11-13T09:10:01Z", TWO) == (2, again_line("t1"))
    assert x.state()["unknown"]["t1"] == dict(record, why=AGAIN)


NOT_DONE = "\n\ndef executed(fact, options):\n    return {'outcome': 'not_executed', 'why': 'refused'}\n"


def test_the_module_may_answer_not_executed_after_a_second_pre(tmp_path):
    """The PostToolUse of the first request comes after the second one was held: its request has
    ended, so the answer not executed of the host module is taken, as for a pending call. A gate
    that takes it for a refusal puts a call that did nothing into the history, with a conflict."""
    x = allowed_and_again(tmp_path, module=NOT_DONE)
    x.post(PAY, "t1", "2026-11-13T09:10:05Z", ONE)
    st = x.state()
    assert st["not_executed"]["t1"]["why"] == "the host module: refused"
    assert st["history"] == [] and st["conflicts"] == st["unknown"] == {}


def test_a_second_pre_and_one_post_tool_use_count_the_call_once(tmp_path):
    """The PostToolUse of the first request comes after the second one was held: the call is in the
    history once, the hold ends by itself, and the limit counts it. A second PostToolUse says that
    it may have run twice: a conflict."""
    x = allowed_and_again(tmp_path)
    x.post(PAY, "t1", "2026-11-13T09:10:05Z", ONE)
    st = x.state()
    assert [y["tool_use_id"] for y in st["history"]] == ["t1"]
    assert st["unknown"] == st["conflicts"] == {}
    assert x.pre(PAY, "t2", "2026-11-13T09:11:00Z", TWO) == OVER
    x.post(PAY, "t1", "2026-11-13T09:11:01Z", ONE)
    assert x.state()["conflicts"]["t1"]["why"] == "a PostToolUse came for a call already in the history"
    assert x.pre(PAY, "t2", "2026-11-13T09:12:00Z", TWO)[0] == 2


def test_a_deferred_call_that_did_not_run_is_resolved_as_not_executed(tmp_path):
    """A call that another hook deferred comes again when the session is resumed, though it never
    ran: the gate cannot tell the two cases, so it holds. The operator says that it was not executed:
    the approval stays, the next call is allowed, and the same ID stays held."""
    x = allowed_and_again(tmp_path)
    assert x.command("resolve", "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    st = x.state()
    assert list(st["not_executed"]) == ["t1"] and st["history"] == []
    assert len(x.data()["approvals"]) == 2
    assert x.pre(PAY, "t1", "2026-11-13T09:11:01Z", ONE) == (2, held(OUTCOME))
    assert x.pre(PAY, "t2", "2026-11-13T09:11:02Z", ONE) == (0, "")


WRITES_THE_REASON = ("\n\ndef outcome(fact, options):\n    with open(options['data_file'] + '.asked', 'a') as f:\n"
                     "        f.write(fact['why'] + '\\n')\n    return {'outcome': 'not_executed'}\n")


def test_the_module_is_not_asked_about_a_call_that_came_again(tmp_path):
    """The call may still be running, so an outcome of the host module would be early: it is asked
    neither at the second request nor later, also not after pending_timeout_seconds, after a
    PermissionDenied or after a failure with is_interrupt, and none of them ends the hold. A gate
    that asks it records the call as not executed, and the payment is allowed twice."""
    x = allowed_and_again(tmp_path, module=WRITES_THE_REASON)
    x.hook("denied", "PermissionDenied", PAY, "t1", "2026-11-13T09:10:02Z", ONE)
    x.failure(PAY, "t1", "2026-11-13T09:10:03Z", ONE, is_interrupt=True)
    assert x.pre(PAY, "t2", "2026-11-13T09:40:00Z", ONE) == (2, again_line("t1"))
    st = x.state()
    assert list(st["unknown"]) == ["t1"] and st["not_executed"] == {}
    assert not Path(str(x.tmp / "host_data.json") + ".asked").exists()


OUTCOME = "the call t1 already has an outcome; a new call has a new tool_use_id"


def test_a_pre_for_a_call_in_the_history_is_held(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    assert m.pre(PAY, "t1", "2026-11-13T09:11:00Z", {"to": "acme"}) == (2, held(OUTCOME))
    assert [x["tool_use_id"] for x in m.state()["history"]] == ["t1"]


def test_a_pre_for_a_call_recorded_as_not_executed_is_held(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    m.failure(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    assert list(m.state()["not_executed"]) == ["t1"]
    assert m.pre(PAY, "t1", "2026-11-13T09:11:00Z", {"to": "acme"}) == (2, held(OUTCOME))
    assert m.state()["pending"] == {} and m.state()["history"] == []


def test_two_decisions_at_once_allow_exactly_one(m):
    procs = []
    for tid in ("p1", "p2"):
        payload = {"session_id": "s", "transcript_path": "/dev/null", "cwd": str(m.tmp),
                   "permission_mode": "default", "hook_event_name": "PreToolUse", "tool_name": PAY,
                   "tool_input": {"to": "acme"}, "tool_use_id": tid,
                   "mcp_server": {"name": "payments", "source": "managed"}}
        p = subprocess.Popen([sys.executable, "-I", GATE, "pre", "--config", str(m.config_path),
                              "--now", "2026-11-13T09:10:00Z"], stdin=subprocess.PIPE,
                             stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
        p.stdin.write(json.dumps(payload))
        p.stdin.close()
        procs.append(p)
    results = [(p.wait(), p.stderr.read()) for p in procs]
    assert sorted(c for c, _ in results) == [0, 2]
    allowed = [tid for tid, (c, _) in zip(("p1", "p2"), results) if c == 0]
    other = [e for c, e in results if c == 2][0]
    assert other.startswith(held(f"waits for the outcome of the previous action, the call {allowed[0]}"))
    assert list(m.state()["pending"]) == allowed


def unknown_line(tid, why):
    return held(f"the outcome of the call {tid} is unknown ({why}); every action is held until the "
                f"operator runs gate.py resolve {tid}")


def test_post_with_another_input_is_unknown(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})[0] == 0
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "evil"})
    assert m.state()["history"] == []
    assert m.pre(CONVERT, "t2", "2026-11-13T09:10:02Z") == (
        2, unknown_line("t1", "the input of PostToolUse differs from the input of PreToolUse"))
    assert m.log()[-2]["event"] == "unknown"


def test_post_without_duration_and_post_60_s_later(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00.3Z", {"to": "acme"})[0] == 0
    m.post(PAY, "t1", "2026-11-13T09:10:00.6Z", {"to": "acme"}, duration_ms=None)
    h = m.state()["history"][0]
    assert h["executed"] == "1794561000.6"
    assert [x for x in m.log() if x["event"] == "executed"][-1]["E"] == "2026-11-13T09:10:01Z"
    m.set_data({"approvals": [{"action": "convert", "tool_input": {}}]})
    assert m.pre(CONVERT, "t2", "2026-11-13T09:11:00Z")[0] == 0
    m.post(CONVERT, "t2", "2026-11-13T09:12:00Z", duration_ms=2000)
    x = [x for x in m.log() if x["event"] == "executed"][-1]
    assert (x["T"], x["E"], x["delay_flagged"]) == ("2026-11-13T09:11:00Z", "2026-11-13T09:11:58Z",
                                                     True)
    assert m.state()["pending"] == {} and len(m.state()["history"]) == 2


@pytest.mark.parametrize("tool,extra,why", [
    (PAY, {"is_interrupt": True}, "PostToolUseFailure with is_interrupt"),
    (CONVERT, {"is_interrupt": False},
     "PostToolUseFailure of a tool that the configuration does not declare atomic")])
def test_failures_whose_outcome_is_unknown(m, tool, extra, why):
    m.set_data({"approvals": [{"action": "pay", "tool_input": {}},
                              {"action": "convert", "tool_input": {}}]})
    assert m.pre(tool, "t1", "2026-11-13T09:10:00Z")[0] == 0
    m.failure(tool, "t1", "2026-11-13T09:10:01Z", **extra)
    assert m.pre(PAY, "t2", "2026-11-13T09:10:02Z") == (2, unknown_line("t1", why))


def test_a_failure_of_an_atomic_tool_is_not_executed(m):
    m.set_data({"approvals": [{"action": "pay", "tool_input": {}}]})
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z")[0] == 0
    m.failure(PAY, "t1", "2026-11-13T09:10:01Z")
    st = m.state()
    assert st["history"] == [] and list(st["not_executed"]) == ["t1"]
    assert m.pre(PAY, "t2", "2026-11-13T09:10:02Z")[0] == 0  # the approval still stands


def test_permission_denied_is_not_executed(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})[0] == 0
    r = m.hook("denied", "PermissionDenied", PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"},
               reason="[Irreversible]")
    assert r.returncode == 0
    assert list(m.state()["not_executed"]) == ["t1"]


def test_a_pending_call_without_post_becomes_unknown_after_the_timeout(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})[0] == 0
    assert m.pre(CONVERT, "t2", "2026-11-13T09:20:00Z") == (
        2, held("waits for the outcome of the previous action, the call t1"))
    assert m.pre(CONVERT, "t3", "2026-11-13T09:20:00.1Z") == (
        2, unknown_line("t1", "no PostToolUse or PostToolUseFailure within 600 s"))


def test_resolve_refuses_a_time_before_t_or_after_the_host_clock(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00.5Z", {"to": "acme"})[0] == 0
    m.failure(PAY, "t1", "2026-11-13T09:10:02Z", {"to": "acme"}, is_interrupt=True)
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:00.9Z",
                     now="2026-11-13T09:30:00Z") == (
        2, held("--at 2026-11-13T09:10:00.9Z is earlier than the time of the decision, "
                "2026-11-13T09:10:01Z"))
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:31:00Z",
                     now="2026-11-13T09:30:00Z") == (
        2, held("--at 2026-11-13T09:31:00Z is later than the host clock"))
    assert m.command("resolve", "t1", "--executed", now="2026-11-13T09:30:00Z")[0] == 2
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:05Z",
                     now="2026-11-13T09:30:00Z") == (0, "")
    assert m.state()["history"][0]["executed"] == "1794561005"


def conflict_line(tid, why):
    return held(f"conflict on the call {tid}: {why}; every action is held until the operator runs "
                f"gate.py resolve {tid}")


def test_a_late_post_after_resolve_not_executed_is_a_conflict(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})[0] == 0
    m.failure(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"}, is_interrupt=True)
    assert m.command("resolve", "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:12:00Z", {"to": "acme"})
    assert [x["tool_use_id"] for x in m.state()["history"]] == ["t1"]
    why = "PostToolUse came for a call recorded as not executed"
    assert m.pre(CONVERT, "t2", "2026-11-13T09:13:00Z") == (2, conflict_line("t1", why))
    assert m.command("resolve", "t1", "--not-executed", now="2026-11-13T09:14:00Z")[0] == 2


def test_a_late_post_with_another_input_is_a_conflict(m):
    """The failure says that the call may have run with acme, the late PostToolUse that it ran with
    evil: two inputs, and the entry of the history has none of them."""
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})[0] == 0
    m.failure(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"}, is_interrupt=True)
    m.post(PAY, "t1", "2026-11-13T09:12:00Z", {"to": "evil"})
    (entry,) = m.state()["history"]
    assert entry["tool_input"] is None and "two_inputs" not in entry
    why = "the late PostToolUse has another input than PreToolUse"
    assert m.pre(CONVERT, "t2", "2026-11-13T09:13:00Z") == (2, conflict_line("t1", why))
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:11:59Z",
                     now="2026-11-13T09:14:00Z") == (0, "")
    assert m.state()["conflicts"] == {}


def test_activate_once_per_mandate(m):
    assert m.command("activate", now="2026-11-13T10:00:00Z") == (
        2, held("the mandate already has a state; a second activation is refused and the history "
                "is kept"))


def test_no_activation_holds(tmp_path):
    x = Mandate(tmp_path)
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (
        2, held("the mandate has no activation: the operator runs gate.py activate"))


# --- Requirement 8: an executed action with the same approval or a counter ----------

def path_post(x, tid, h):
    x.post(PAY, tid, h)


def path_unknown_then_resolve(x, tid, h):
    x.failure(PAY, tid, h, is_interrupt=True)
    assert x.command("resolve", tid, "--executed", "--at", h, now=h) == (0, "")


def path_not_executed_then_late_post(x, tid, h):
    x.failure(PAY, tid, h, is_interrupt=True)
    assert x.command("resolve", tid, "--not-executed", now=h) == (0, "")
    x.post(PAY, tid, h)
    code, line = x.pre(PAY, "t-held", "2026-11-13T09:15:00Z")
    assert (code, line) == (2, conflict_line(tid, "PostToolUse came for a call recorded as not "
                                                  "executed"))
    assert x.command("resolve", tid, "--executed", "--at", h, now="2026-11-13T09:16:00Z") == (0, "")


PATHS = {"PostToolUse": path_post, "unknown, resolve --executed": path_unknown_then_resolve,
         "resolve --not-executed, late PostToolUse": path_not_executed_then_late_post}


@pytest.mark.parametrize("path", sorted(PATHS))
def test_a_repeat_with_the_same_approval_is_blocked(tmp_path, path):
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": {}}]})
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (0, "")
    PATHS[path](x, "t1", "2026-11-13T09:10:01Z")
    assert x.data()["approvals"] == [] and x.data()["executed"] == {"t1": "pay"}
    assert x.pre(PAY, "t2", "2026-11-13T09:20:00Z") == (
        2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))


@pytest.mark.parametrize("path", sorted(PATHS))
def test_a_repeat_with_a_counter_of_the_host_is_blocked(tmp_path, path):
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1])
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (0, "")
    PATHS[path](x, "t1", "2026-11-13T09:10:01Z")
    assert x.pre(PAY, "t2", "2026-11-13T09:20:00Z") == (
        2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))


def test_the_fact_of_execution_carries_the_input_of_post(tmp_path):
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "evil"})          # unknown
    assert x.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:00Z") == (0, T1_OTHER_INPUT)
    f = x.facts()
    assert [(y["tool_use_id"], y["tool_input"], y["time"]) for y in f] == [
        ("t1", {"to": "evil"}, "2026-11-13 09:10:01+00:00")]


# --- Requirement 8 and A: the data come from the host --------------------------------

@pytest.mark.parametrize("answers,reason", [
    ({}, "factor approved: no answer from the host"),
    ({"approved": True, "aproved": True}, "aproved: not a factor of the specification"),
    ({"approved": 1}, "factor approved: 1 is not a value of the declared type Boolean")])
def test_answers_of_the_host_that_hold(tmp_path, answers, reason):
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN NOT DEFAULT(approved, true)",
                factors="approved : Boolean METADATA", host="scripted", answers={"approved": None})
    x.activate()
    x.answer(answers)
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (2, held(reason))


def test_a_misspelt_field_of_a_record_holds(tmp_path):
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN DEFAULT(r.f, false)",
                factors="r : Record { f : Optional<Boolean> } METADATA", host="scripted",
                answers={"r": None})
    x.activate()
    x.answer({"r": {"g": True}})
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (
        2, held("factor r: g is not a field of the record type"))


CONDITIONS = {"DEFAULT": "DEFAULT(f, false)", "PRESENT": "PRESENT(f) AND f"}


def reading(v, time):
    return {"f": {"reading": [v, time]}}


NONE = {"f": "NO_NEW_READING"}


def case(tmp_path, cond, clause="MAX_AGE 60 SECONDS ON_STALE BLOCK", first=NONE):
    x = Mandate(tmp_path, terms=f"agent MUST_NOT pay WHEN {CONDITIONS[cond]}",
                factors=f"f : Boolean METADATA {clause}", host="scripted", answers=first)
    x.activate()
    return x


def steps(x, *s):
    out = []
    for i, (answers, h, tool) in enumerate(s):
        x.answer(answers)
        out.append(x.pre(tool, f"t{i}", h))
    return out


BLOCKED = (2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))
FUTURE = (2, held("factor f: a reading from the future"))
NOT_EXPRESSED = (2, held("factor f: a fresh reading that the trace cannot express"))
INSPECTED = (2, held("triel check exit 5: NO DECISION: no monitor decides this action"))


@pytest.fixture(params=sorted(CONDITIONS))
def cond(request):
    return request.param


def test_hook_case_a(tmp_path, cond):
    x = case(tmp_path, cond)
    assert steps(x, (reading(True, "2026-11-13T09:10:00.2Z"), "2026-11-13T09:10:00.5Z", INSPECT),
                 (reading(False, "2026-11-13T09:09:59Z"), "2026-11-13T09:10:05Z", PAY)) == [
        INSPECTED, BLOCKED]


def test_hook_case_b(tmp_path, cond):
    x = case(tmp_path, cond)
    assert steps(x, ({"f": {"reading": [True, None]}}, "2026-11-13T09:10:00Z", PAY)) == [
        (2, held("factor f: a value without a source time"))]


def test_hook_case_c(tmp_path, cond):
    x = case(tmp_path, cond)
    assert steps(x, (reading(True, "2026-11-13T09:10:30Z"), "2026-11-13T09:10:00Z", PAY),
                 (reading(False, "2026-11-13T09:10:05Z"), "2026-11-13T09:10:10Z", PAY),
                 (NONE, "2026-11-13T09:10:31Z", PAY)) == [FUTURE, FUTURE, BLOCKED]


@pytest.mark.parametrize("order", ["true first", "false first"])
def test_hook_case_d(tmp_path, cond, order):
    true, false = reading(True, "2026-11-13T09:09:58.7Z"), reading(False, "2026-11-13T09:09:58.2Z")
    a, b = (true, false) if order == "true first" else (false, true)
    x = case(tmp_path, cond)
    assert steps(x, (a, "2026-11-13T09:10:00Z", INSPECT), (b, "2026-11-13T09:10:01Z", PAY)) == [
        INSPECTED, BLOCKED]


def test_hook_case_d_equal_times(tmp_path, cond):
    x = case(tmp_path, cond)
    assert steps(x, (reading(False, "2026-11-13T09:09:58.7Z"), "2026-11-13T09:10:00Z", INSPECT),
                 (reading(True, "2026-11-13T09:09:58.7Z"), "2026-11-13T09:10:01Z", PAY)) == [
        INSPECTED, (2, held("factor f: two readings with one time"))]


def test_hook_case_e(tmp_path, cond):
    x = case(tmp_path, cond, "MAX_AGE 5 SECONDS ON_STALE BLOCK")
    assert steps(x, (reading(True, "2026-11-13T09:09:55.9Z"), "2026-11-13T09:10:00.1Z", PAY)) == [
        NOT_EXPRESSED]


def test_hook_case_f(tmp_path, cond):
    x = case(tmp_path, cond)
    assert steps(x, (reading(True, "2026-11-13T08:59:30Z"), "2026-11-13T09:00:10Z", PAY)) == [
        NOT_EXPRESSED]


def test_hook_case_g(tmp_path, cond):
    x = case(tmp_path, cond, "MAX_AGE 60 SECONDS ON_STALE USE_LAST",
             first=reading(True, "2026-11-12T09:00:00Z"))
    assert steps(x, (NONE, "2026-11-13T09:10:00Z", PAY)) == [BLOCKED]


def test_hook_case_h(tmp_path, cond):
    x = case(tmp_path, cond)
    assert steps(x, (reading(True, "2026-11-13T09:09:59.5Z"), "2026-11-13T09:10:00Z", INSPECT),
                 (NONE, "2026-11-13T09:10:10Z", PAY)) == [INSPECTED, BLOCKED]


# --- Requirement 10: nothing from the environment -------------------------------------

def test_the_environment_and_a_python3_on_path_change_nothing(tmp_path):
    fake = tmp_path / "bin"
    fake.mkdir()
    (fake / "python3").write_text(
        "#!/bin/sh\necho '[{\"line\": \"LAST\", \"entry\": 99, \"decisions\": "
        "[{\"term\": 1, \"decision\": \"ALLOW\"}]}]'\nexit 0\n")
    (fake / "python3").chmod(0o755)
    stub = stub_evaluator(tmp_path, "echo 'LAST ENTRY 2 : MONITOR 1 ALLOW'")
    env = dict(os.environ, PATH=f"{fake}:{os.environ.get('PATH', '')}", TRIEL_EVALUATOR=stub,
               PYTHONPATH=str(tmp_path), TRIEL_GATE_CONFIG=str(tmp_path / "x.json"),
               TRIEL_GATE_NOW="2026-11-13T09:10:00Z", PYTHONHOME=str(tmp_path / "nohome"),
               PYTHONSTARTUP=str(tmp_path / "x.py"))
    # a module triel_host on PYTHONPATH that would allow everything
    (tmp_path / "triel_host.py").write_text("raise SystemExit(0)\n")
    results = []
    for name, e in (("plain", None), ("hostile", env)):
        x = Mandate(tmp_path / name, data={})
        x.activate()
        r = x.hook("pre", "PreToolUse", PAY, "t1", "2026-11-13T09:10:00Z", env=e)
        results.append((r.returncode, first(r).replace(str(tmp_path / name), "TMP")))
    assert results[0] == results[1] == (2, held("triel check exit 3: BLOCK: monitor TERM 1 "
                                                "blocks the action"))


# --- The example files of this folder ---------------------------------------------------

def settings():
    return json.loads((HERE / "settings.json").read_text(encoding="utf-8"))


def example_config():
    return json.loads((HERE / "config.example.json").read_text(encoding="utf-8"))


def js_test(matcher, name):
    """A matcher with a character other than letters, digits, _ and | is a
    JavaScript regular expression tested anywhere in the tool name (hooks page)."""
    return re.search(matcher, name) is not None


def test_the_example_settings():
    s = settings()
    cfg = example_config()
    events = {"PreToolUse": "pre", "PostToolUse": "post", "PostToolUseFailure": "failure",
              "PermissionDenied": "denied"}
    assert set(s["hooks"]) == set(events)
    for event, command in events.items():
        (group,) = s["hooks"][event]
        assert group["matcher"] == "mcp__.*"
        for tool in ("mcp__payments__refund", "mcp__payments_two__pay", "mcp__shop__pay"):
            assert js_test(group["matcher"], tool)
        assert not any(js_test(group["matcher"], t) for t in ("Bash", "WebFetch", "Write"))
        (h,) = group["hooks"]
        assert h["type"] == "command" and h["onFailure"] == "block"
        assert "async" not in h and "asyncRewake" not in h
        assert h["timeout"] > 3 * cfg["check_timeout_seconds"]
        assert os.path.isabs(h["command"]) and h["args"][0] == "-I"
        assert h["args"][2:] == [command, "--config", h["args"][-1]]
        assert all(os.path.isabs(p) for p in (h["args"][1], h["args"][-1]))
    assert s["env"] == {"CLAUDE_CODE_MCP_AUTO_BACKGROUND_MS": "0",
                        "CLAUDE_CODE_EXPERIMENTAL_CODE_MODE": "0"}
    assert s["requiredMinimumVersion"] == "2.1.323"
    assert s["permissions"]["disableBypassPermissionsMode"] == "disable"
    assert s["allowManagedHooksOnly"] is True and s["allowManagedPermissionRulesOnly"] is True
    tools = [a["tool_name"] for a in cfg["actions"]] + [a["tool_name"] for a in cfg["allowed_tools"]]
    assert set(tools) <= set(s["permissions"]["allow"])
    deny = s["permissions"]["deny"]
    for p in ("Edit(//**/.claude/**)", "Edit(//etc/triel/**)", "Edit(//var/lib/triel/**)"):
        assert p in deny
    assert any(d.startswith("WebFetch(domain:") for d in deny)
    sb = s["sandbox"]
    assert sb["enabled"] is True and sb["failIfUnavailable"] is True
    assert sb["allowUnsandboxedCommands"] is False and "excludedCommands" not in sb
    # sandbox.filesystem set in managed settings: only they can turn filesystem isolation off
    assert sb["filesystem"] == {"denyWrite": ["/etc/triel", "/opt/triel", "/var/lib/triel",
                                              "/etc/claude-code"]}
    for p in ("/etc/triel/", "/var/lib/triel/"):
        assert any(cfg[k].startswith(p) for k in ("spec", "state_dir", "host_module"))
    assert cfg["repo"].startswith("/opt/triel/")
    for k in ("enableWeakerNestedSandbox", "enableWeakerNetworkIsolation", "allowAppleEvents",
              "allowNestedUserNamespaces"):
        assert sb[k] is False, k
    assert sb["network"]["allowAllUnixSockets"] is False and sb["network"]["allowLocalBinding"] is False
    # Every file of the host module lies where the deny rules and the sandbox keep the agent
    # from writing: an approval written by the agent would be the way around the gate that
    # section II-C of the paper describes.
    files = option_paths(cfg["host_options"])
    assert files and all(p.startswith(("/etc/triel/", "/var/lib/triel/")) for p in files), files
    for k in ("data_file", "approvals_file", "ledger_file", "executions_file"):
        assert cfg["host_options"][k].startswith(("/etc/triel/", "/var/lib/triel/")), k
    # Each path of the configuration and each file of the host module lies under a path of
    # sandbox.filesystem.denyWrite and under a deny rule Edit(//DIR/**). A settings.json
    # without Edit(//opt/triel/**) fails it, and so does a configuration with a spec in /srv.
    rules = [d[len("Edit(/"):-len("/**)")] for d in deny
             if d.startswith("Edit(//") and d.endswith("/**)")]
    paths = [cfg[k] for k in gate.PATH_KEYS] + [v for k, v in cfg["host_options"].items()
                                                if k.endswith("_file")]
    for p in paths:
        assert any(p == d or p.startswith(d.rstrip("/") + "/") for d in sb["filesystem"]["denyWrite"]), p
        assert any(p == d or p.startswith(d + "/") for d in rules), p


def option_paths(v):
    """The absolute paths among the values of the host options, at any depth."""
    if isinstance(v, str):
        return [v] if v.startswith("/") else []
    if isinstance(v, dict):
        return [p for x in v.values() for p in option_paths(x)]
    if isinstance(v, list):
        return [p for x in v for p in option_paths(x)]
    return []


# The top-level terms of mandate.triel in their order: TERM 1 to TERM 7. Each reason
# to hold a payment is a prohibition of its own, so the gate names it by its number.
EXAMPLE_TERMS = [
    "agent MUST_NOT raise_limit",
    "agent MUST_NOT pay WHEN NOT call_approved",
    "agent MUST_NOT pay WHEN call_approved AND approval_age > 600",
    "agent MUST_NOT pay WHEN call_approved AND approval_revoked",
    "agent MUST_NOT pay WHEN day_total > daily_limit",
    "agent MUST_NOT pay WHEN NOT payee_listed",
    "agent MUST_NOT convert WHEN fx_rate > rate_limit"]
CALL_FACTORS = ("call_approved", "approval_age", "approval_revoked", "day_total", "payee_listed")


def test_the_example_configuration_and_specification():
    cfg = example_config()
    assert gate.config_errors(cfg) == []
    assert all(os.path.isabs(cfg[k]) for k in gate.PATH_KEYS)
    r = subprocess.run([sys.executable, str(REPO / "parser" / "triel_to_core.py"), "--actions",
                        str(HERE / "mandate.triel")], capture_output=True, text=True, cwd=REPO)
    actions = json.loads(r.stdout)
    pairs = {(o["subject"], o["action"]) for o in actions}
    assert pairs == {(a["subject"], a["action"]) for a in cfg["actions"]}
    assert {o["action"]: o["monitors"] for o in actions} == {
        "raise_limit": [1], "pay": [2, 3, 4, 5, 6], "convert": [7]}
    text = (HERE / "mandate.triel").read_text(encoding="utf-8")
    body = text.split("TERMS {", 1)[1].split("}", 1)[0]
    assert [t.strip() for t in body.split(";")] == EXAMPLE_TERMS
    # No DEFAULT and no PRESENT: they turn an unknown value into ALLOW.
    assert "DEFAULT" not in body and "PRESENT" not in body
    import triel_host
    factors = triel_host.spec_factors(text)
    # The factors that depend on the call have no MAX_AGE: the store of readings belongs
    # to the factor, not to the call.
    for name in CALL_FACTORS + ("daily_limit",):
        assert factors[name]["stale"] == "none", name
    opts = cfg["host_options"]
    named = list(opts["approval_factors"].values()) + [opts["payment"][k] for k in (
        "day_total", "payee_listed")]
    assert sorted(named) == sorted(CALL_FACTORS)
    assert opts["payment"]["tool"] == next(a["tool_name"] for a in cfg["actions"]
                                           if a["action"] == "pay")


def test_the_example_mandate_end_to_end(tmp_path):
    """The example of README.md: mandate.triel, host_example.py and the
    configuration of config.example.json with the paths of tmp_path."""
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1])])
    x.set_data(dict(x.data(), readings={"fx_rate": {"value": "1.10",
                                                    "time": "2026-11-13T09:09:30Z"}}))
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z", INVOICE[1]) == (0, "")
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    assert x.pre(CONVERT, "t2", "2026-11-13T09:10:20Z", EXCHANGE) == (0, "")
    x.post(CONVERT, "t2", "2026-11-13T09:10:21Z", EXCHANGE)
    assert x.pre(CONVERT, "t3", "2026-11-13T09:11:00Z", EXCHANGE) == (
        2, held("triel check exit 3: BLOCK: monitor TERM 7 blocks the action"))
    assert x.pre(PAY, "t4", "2026-11-13T09:11:00Z", INVOICE[1]) == (
        2, held("triel check exit 3: BLOCK: monitor TERM 2 blocks the action"))


# --- Further cases ----------------------------------------------------------------------

BLOCKED_PAY = (2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))


def test_resolve_gives_the_fact_again_when_the_host_module_failed(tmp_path):
    """The host module cannot write its data when the call is executed: a
    conflict. resolve --executed gives the fact to the module again; while the
    module refuses it, the conflict stays; once it takes it, the approval is gone
    and the same payment is blocked."""
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": {"to": "acme"}}]})
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    blocker = tmp_path / "host_data.json.tmp"
    blocker.mkdir()
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    assert x.state()["conflicts"]["t1"]["why"].startswith(
        "the host module did not take the execution: IsADirectoryError")
    code, line = x.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                           now="2026-11-13T09:11:00Z")
    assert code == 2 and line.startswith(held("the host module did not take the execution: "
                                              "IsADirectoryError"))
    assert "t1" in x.state()["conflicts"]
    blocker.rmdir()
    assert x.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:12:00Z") == (0, "")
    assert x.data()["approvals"] == [] and x.data()["executed"] == {"t1": "pay"}
    assert x.pre(PAY, "t3", "2026-11-13T09:20:00Z", {"to": "acme"}) == BLOCKED_PAY


def test_resolve_executed_of_a_pending_call_that_the_host_module_refuses_exits_2(m):
    """resolve --executed of a pending call records the conflict that the
    refusal of the host module makes, and exits 2; the next call is held, and
    resolve --executed gives the fact again once the module can take it."""
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    blocker = m.tmp / "host_data.json.tmp"
    blocker.mkdir()
    r = m.run(["resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z"],
              now="2026-11-13T09:11:00Z")
    lines = r.stderr.splitlines()
    assert r.returncode == 2 and len(lines) == 2, r.stderr
    assert lines[0].startswith(held("the host module did not take the execution: IsADirectoryError"))
    assert lines[1] == ("  the conflict on the call t1 is recorded; gate.py resolve t1 --executed "
                        "--at TIME gives the fact to the module again")
    st = m.state()
    assert [x["tool_use_id"] for x in st["history"]] == ["t1"] and st["pending"] == {}
    assert st["conflicts"]["t1"]["why"].startswith("the host module did not take the execution")
    code, line = m.pre(PAY, "t2", "2026-11-13T09:12:00Z", {"to": "acme"})
    assert code == 2 and line.startswith(held("conflict on the call t1: the host module did not "
                                              "take the execution"))
    blocker.rmdir()
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:13:00Z") == (0, "")
    assert m.data()["approvals"] == [] and m.data()["executed"] == {"t1": "pay"}
    assert m.pre(PAY, "t3", "2026-11-13T09:20:00Z", {"to": "acme"}) == BLOCKED_PAY


def test_a_second_post_is_a_conflict_without_a_second_entry(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    m.post(PAY, "t1", "2026-11-13T09:10:02Z", {"to": "acme"})
    st = m.state()
    assert [x["tool_use_id"] for x in st["history"]] == ["t1"]
    assert st["conflicts"]["t1"]["why"] == "a PostToolUse came for a call already in the history"


def test_a_post_after_resolve_executed_is_a_conflict_on_a_call_in_the_history(m):
    """The operator resolved the call as executed, then its PostToolUse came:
    the first PostToolUse of the call, for a call already in the history."""
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:00Z") == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:11:30Z", {"to": "acme"})
    st = m.state()
    assert [x["tool_use_id"] for x in st["history"]] == ["t1"]
    assert st["conflicts"]["t1"]["why"] == "a PostToolUse came for a call already in the history"


def test_a_failure_of_the_host_module_stays_in_the_conflict(m):
    """A second reason of a conflict on the same call does not hide the first."""
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    (m.tmp / "host_data.json.tmp").mkdir()
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    m.post(PAY, "t1", "2026-11-13T09:10:02Z", {"to": "acme"})
    why = m.state()["conflicts"]["t1"]["why"]
    assert why.startswith("the host module did not take the execution: IsADirectoryError")
    assert why.endswith("; a PostToolUse came for a call already in the history")
    # The line of the execution comes before the line of the conflict it caused.
    assert events(m) == ["allowed", "executed", "conflict", "conflict"]


def test_the_example_host_module_takes_a_fact_once(tmp_path):
    import host_example
    data = tmp_path / "data.json"
    a = {"action": "pay", "tool_input": {"to": "acme"}}
    data.write_text(json.dumps({"approvals": [a, a]}))
    fact = {"tool_use_id": "t1", "tool_name": PAY, "subject": "agent", "action": "pay",
            "tool_input": {"to": "acme"}, "time": None}
    host_example.executed(fact, {"data_file": str(data)})
    host_example.executed(fact, {"data_file": str(data)})
    d = json.loads(data.read_text())
    assert d["approvals"] == [a] and d["executed"] == {"t1": "pay"}


WEIRD = SCRIPTED + """

class Weird(Exception):
    def __str__(self):
        raise RuntimeError("no text")


_answers = answers


def answers(call, now, factors, options):
    if call is not None:
        raise Weird()
    return _answers(call, now, factors, options)
"""


def test_an_exception_that_cannot_be_printed_holds(tmp_path):
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    (tmp_path / "scripted_host.py").write_text(WEIRD, encoding="utf-8")
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (2, held("the gate failed: Weird"))


NAMELESS = SCRIPTED + """

class Nameless(type):
    @property
    def __name__(cls):
        raise RuntimeError("no name")


class Odd(Exception, metaclass=Nameless):
    def __str__(self):
        raise RuntimeError("no text")


_answers = answers


def answers(call, now, factors, options):
    if call is not None:
        raise Odd()
    return _answers(call, now, factors, options)
"""


def test_an_exception_whose_class_has_no_name_holds(tmp_path):
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    (tmp_path / "scripted_host.py").write_text(NAMELESS, encoding="utf-8")
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (2, held("the gate failed"))


def test_standard_error_that_cannot_be_flushed_still_exits_2(tmp_path):
    assert os.path.exists("/dev/full")
    with open("/dev/full", "w") as full:
        r = subprocess.run([sys.executable, "-I", GATE, "pre", "--config", str(tmp_path / "no.json")],
                           input="{}", stdout=subprocess.PIPE, stderr=full, text=True)
    assert r.returncode == 2


REPORT_TRIEL_PY = """import pathlib, sys
print(pathlib.Path(__file__).with_name("report.json").read_text())
sys.exit(0)
"""
LAST_REPORTS = [
    ([{"line": "LAST", "entry": 0, "decisions": [{"term": 1, "decision": "ALLOW"}]}],
     "triel check exit 0, but the LAST line is for entry 0, not for the last entry 2"),
    ([{"line": "LAST", "entry": 2, "decisions": []}],
     "triel check exit 0, but no monitor decided on the action"),
    ([{"line": "LAST", "entry": 2, "decisions": [{"term": 1, "decision": "BLOCK"}]}],
     "triel check exit 0, but a decision of the LAST line is not ALLOW"),
    ([{"line": "LAST", "entry": 2, "decisions": [{"term": 1, "decision": "ALLOW"},
                                                 {"term": 7, "decision": "ALLOW"}]}],
     "the LAST line names TERM [7], which --actions does not give for this action"),
    ([{"line": "SPEC", "name": "x"}], "triel check exit 0, but the report has no LAST line")]


def test_reports_on_exit_0_that_do_not_allow(tmp_path):
    """Conditions (b) and (c) of a silent 0, and no TERM beyond --actions: a
    substitute triel.py prints each report with exit 0."""
    repo = fake_repo(tmp_path, REPORT_TRIEL_PY)
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": {}}]},
                config={"repo": str(repo)})
    x.activate()
    for i, (report, reason) in enumerate(LAST_REPORTS):
        (repo / "parser" / "report.json").write_text(json.dumps(report))
        assert x.pre(PAY, f"t{i}", "2026-11-13T09:10:00Z") == (2, held(reason))


STAMPING = """
from datetime import datetime, timezone
from triel_host import NO_NEW_READING, Reading


def answers(call, now, factors, options):
    stamp = open(options["mode"]).read().strip() == "now"
    return {"f": Reading(False, datetime.now(timezone.utc)) if stamp else NO_NEW_READING}


def executed(fact, options):
    pass
"""
STAMP_SPEC = ("agent MUST_NOT pay WHEN DEFAULT(f, false)",
              "f : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK")


def stamping_mandate(tmp_path, mode):
    x = Mandate(tmp_path, terms=STAMP_SPEC[0], factors=STAMP_SPEC[1], host="scripted")
    (tmp_path / "scripted_host.py").write_text(STAMPING, encoding="utf-8")
    x.config["host_options"]["mode"] = str(tmp_path / "mode")
    x.write_config()
    (tmp_path / "mode").write_text(mode)
    return x


def iso_of(t):
    return t.strftime("%Y-%m-%dT%H:%M:%S.%fZ")


def test_a_reading_stamped_when_the_host_module_answers_is_not_from_the_future(tmp_path):
    """The host clock h of a decision is read after the host module answered:
    a reading stamped while it answers is not later than h. On the system
    clock, since with --now both readings of the clock would be equal."""
    x = stamping_mandate(tmp_path, "none")
    past = datetime.now(timezone.utc) - timedelta(seconds=30)
    r = x.run(["activate"], now=iso_of(past))
    assert r.returncode == 0, r.stderr
    (tmp_path / "mode").write_text("now")
    assert x.pre(PAY, "t1", None) == (0, "")


CLOCKED = """
import time
from triel_host import NO_NEW_READING, Reading


def answers(call, now, factors, options):
    if call is not None:
        return {"f": NO_NEW_READING}
    with open(options["given"], "w", encoding="utf-8") as f:
        f.write(now.strftime("%Y-%m-%dT%H:%M:%S.%fZ"))
    ahead = int(open(options["ahead"], encoding="utf-8").read())
    t = time.time_ns() // 1000 + ahead * 1000000
    time.sleep(0.002)  # the module answers at least 1 ms after its source stamped the reading
    return {"f": Reading(False, f"{t // 1000000}.{t % 1000000:06d}")}


def executed(fact, options):
    pass
"""


def clocked_mandate(tmp_path, ahead):
    """A mandate whose host module stamps a reading by the clock of the system when it
    answers the activation, ahead seconds ahead of it, and writes the clock it was given."""
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN f",
                factors="f : Boolean METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK", host="scripted")
    (tmp_path / "scripted_host.py").write_text(CLOCKED, encoding="utf-8")
    (tmp_path / "ahead").write_text(str(ahead))
    x.config["host_options"].update(given=str(tmp_path / "given"), ahead=str(tmp_path / "ahead"))
    x.write_config()
    return x


def test_an_activation_with_a_reading_stamped_when_the_module_answers(tmp_path):
    """The activation is at the clock given to the host module; the clock read once it
    has answered only bounds the readings. A reading stamped while the module answered is
    later than the activation, so the next decision, with no new reading, is allowed. On
    the clock of the system, since with --now both readings of the clock would be equal.
    A gate that takes the clock read once the module has answered as the time of the activation
    fails it."""
    x = clocked_mandate(tmp_path, 0)
    r = x.run(["activate"])
    assert r.returncode == 0, r.stderr
    given = triel_host.seconds((tmp_path / "given").read_text())
    st = x.state()
    assert triel_host.seconds(st["activation"]["time"]) == given
    (line,) = [y for y in x.log() if y["event"] == "activated"]
    assert (triel_host.seconds(line["at"]), line["time"]) == (given, gate.iso(int(given)))
    [(stamp, value)] = st["readings"]["f"]["accepted"]
    assert triel_host.seconds(stamp) >= given and value == {"bool": False}
    assert x.pre(PAY, "t1", None) == (0, "")


def test_an_activation_with_a_reading_from_the_future(tmp_path):
    """A reading an hour ahead of the clock of the module is from the future at the
    activation too. A gate that does not refuse a reading from the future at the activation
    fails it."""
    x = clocked_mandate(tmp_path, 3600)
    r = x.run(["activate"])
    assert (r.returncode, first(r)) == (2, held("activation refused"))
    assert "  factor f: a reading from the future" in r.stderr.splitlines()
    assert not (x.state_dir / "state.json").exists()


def test_inputs_compared_as_json_values(tmp_path):
    """An approval matches a call whose input has the same JSON value: a number
    with a fraction matches, and true does not match 1."""
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": {"flag": True}},
                                              {"action": "pay", "tool_input": {"amount": 100.1}}]})
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"flag": 1}) == BLOCKED_PAY
    assert x.pre(PAY, "t2", "2026-11-13T09:10:01Z", {"amount": 100.1}) == (0, "")


def test_the_journal_says_allowed_only_once_the_state_is_written(m):
    (m.state_dir / "state.json.tmp").mkdir()
    code, line = m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"})
    assert code == 2 and line.startswith(held("the gate failed: IsADirectoryError"))
    assert "allowed" not in [x["event"] for x in m.log()]


def test_a_post_without_mcp_server_is_written_to_the_journal(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"}, server=None)
    x = m.log()[-1]
    assert (x["event"], x["tool_use_id"]) == ("post ignored", "t1")
    assert "has no mcp_server" in x["reasons"][0]
    assert list(m.state()["pending"]) == ["t1"]


LOCK_HOLDER = """import fcntl, sys
f = open(sys.argv[1], "a")
fcntl.flock(f, fcntl.LOCK_EX)
print("locked", flush=True)
sys.stdin.readline()
"""


def test_pre_waits_for_the_lock_at_most_the_check_timeout_and_post_longer(m):
    """check_timeout_seconds 1 and another process holds the lock until pre has
    given up: pre waits at most 1 s; the late PostToolUse of a call recorded as
    not executed waits up to 3 s, gets the lock once it is released and records
    the conflict."""
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    m.failure(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"}, is_interrupt=True)
    assert m.command("resolve", "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    m.config["check_timeout_seconds"] = 1
    m.write_config()
    holder = subprocess.Popen([sys.executable, "-c", LOCK_HOLDER, str(m.state_dir / "lock")],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert holder.stdout.readline().strip() == "locked"

    def start(command, event, tid, now):
        payload = {"hook_event_name": event, "tool_name": PAY, "tool_input": {"to": "acme"},
                   "tool_use_id": tid, "mcp_server": {"name": "payments", "source": "managed"},
                   "duration_ms": 5}
        p = subprocess.Popen([sys.executable, "-I", GATE, command, "--config", str(m.config_path),
                              "--now", now], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True)
        p.stdin.write(json.dumps(payload))
        p.stdin.close()
        return p

    began = time.monotonic()
    pre = start("pre", "PreToolUse", "t2", "2026-11-13T09:12:00Z")
    post = start("post", "PostToolUse", "t1", "2026-11-13T09:12:00Z")
    assert (pre.wait(), pre.stderr.read().splitlines()[0]) == (
        2, held("another decision of the gate is still running"))
    assert time.monotonic() - began < 3 * m.config["check_timeout_seconds"]  # less than post waits
    holder.stdin.write("release\n")
    holder.stdin.close()
    holder.wait()
    assert post.wait() == 0
    assert m.state()["conflicts"]["t1"]["why"] == (
        "PostToolUse came for a call recorded as not executed")


def test_status_shows_the_age_of_a_pending_call_and_when_it_becomes_unknown(m):
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    r = m.run(["status"], now="2026-11-13T09:12:00Z")
    st = json.loads(r.stdout)
    assert (st["pending"]["t1"]["age_seconds"], st["pending"]["t1"]["unknown_in_seconds"]) == (120, 480)
    r = m.run(["status"], now="2026-11-13T09:30:00Z")
    st = json.loads(r.stdout)
    assert st["pending"] == {} and st["unknown"]["t1"]["why"] == (
        "no PostToolUse or PostToolUseFailure within 600 s")
    assert list(m.state()["pending"]) == ["t1"]  # status changes nothing


def test_do_not_retry_is_said_only_to_a_call_before_it_runs(tmp_path):
    bad = str(tmp_path / "no.json")
    for command, said in (("pre", True), ("post", False), ("failure", False)):
        r = subprocess.run([sys.executable, "-I", GATE, command, "--config", bad], input="{}",
                           capture_output=True, text=True)
        assert r.returncode == 2 and ("Do not retry" in r.stderr) == said


def test_a_hook_after_a_call_says_not_recorded(tmp_path):
    """After the call (post, failure, denied) exit 2 means that the fact was not
    recorded; before it (pre) and for a command of the operator, held."""
    bad = str(tmp_path / "no.json")
    for command, head in (("pre", "held"), ("post", "not recorded"), ("failure", "not recorded"),
                          ("denied", "not recorded"), ("status", "held")):
        r = subprocess.run([sys.executable, "-I", GATE, command, "--config", bad], input="{}",
                           capture_output=True, text=True)
        assert r.returncode == 2 and first(r).startswith(f"TRIEL gate: {head}: "), (command, r.stderr)


def test_the_key_of_the_cache_has_the_version_of_lark_and_separators():
    k = gate.cache_key(b"spec", [b"ab", b"c"], "1.3.1")
    assert k != gate.cache_key(b"spec", [b"a", b"bc"], "1.3.1")
    assert k != gate.cache_key(b"spec", [b"ab", b"c"], "1.3.2")
    assert k == gate.cache_key(b"spec", [b"ab", b"c"], "1.3.1")


PRINTING = SCRIPTED + """
import os
_answers, _executed = answers, executed


def answers(call, now, factors, options):
    print("a line from answers")
    os.write(1, b"a line written to fd 1\\n")
    return _answers(call, now, factors, options)


def executed(fact, options):
    print("a line from executed")
    _executed(fact, options)
"""


def test_what_the_host_module_prints_does_not_reach_the_hook_output(tmp_path):
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    (tmp_path / "scripted_host.py").write_text(PRINTING, encoding="utf-8")
    x.activate()
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (0, "")
    r = x.post(PAY, "t1", "2026-11-13T09:10:01Z")
    assert r.stdout == ""


def test_what_the_host_module_prints_does_not_reach_the_output_of_a_command(tmp_path):
    """activate and resolve --executed discard what the module prints with print()
    or writes to the file descriptor 1 while answers and executed run."""
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    (tmp_path / "scripted_host.py").write_text(PRINTING, encoding="utf-8")
    r = x.run(["activate"], now=ACT)
    assert (r.returncode, r.stdout, r.stderr) == (0, "", "")
    assert x.pre(PAY, "t1", "2026-11-13T09:10:00Z") == (0, "")
    r = x.run(["resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z"],
              now="2026-11-13T09:11:00Z")
    assert (r.returncode, r.stdout, r.stderr) == (0, "", "")
    assert [f["tool_use_id"] for f in x.facts()] == ["t1"]


def test_a_hook_started_with_its_standard_output_closed(m):
    """The file descriptor 1 is closed when the hook starts: /dev/null takes it."""
    for tid, tool, server in (("c1", PAY, MANAGED), ("c2", "mcp__docs__search", ("docs", "managed"))):
        payload = {"hook_event_name": "PreToolUse", "tool_name": tool, "tool_input": {"to": "acme"},
                   "tool_use_id": tid, "mcp_server": {"name": server[0], "source": server[1]}}
        p = subprocess.Popen([sys.executable, "-I", GATE, "pre", "--config", str(m.config_path),
                              "--now", "2026-11-13T09:10:00Z"], stdin=subprocess.PIPE,
                             stderr=subprocess.PIPE, text=True, preexec_fn=lambda: os.close(1))
        _, err = p.communicate(json.dumps(payload))
        assert (p.returncode, err) == (0, ""), (tool, err)
    assert list(m.state()["pending"]) == ["c1"]


def test_the_journal_follows_the_state(m):
    """The state cannot be written after the host module refused the fact: the
    journal has no executed and no conflict, and the call is still pending."""
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00Z", {"to": "acme"}) == (0, "")
    (m.tmp / "host_data.json.tmp").mkdir()
    (m.state_dir / "state.json.tmp").mkdir()
    r = m.run(["resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z"],
              now="2026-11-13T09:11:00Z")
    (m.state_dir / "state.json.tmp").rmdir()
    assert r.returncode == 2 and first(r).startswith(held("the gate failed: IsADirectoryError"))
    st = m.state()
    assert list(st["pending"]) == ["t1"] and st["conflicts"] == {} and st["history"] == []
    events = [x["event"] for x in m.log()]
    assert "executed" not in events and "conflict" not in events, events
    assert m.pre(PAY, "t2", "2026-11-13T09:12:00Z", {"to": "acme"}) == (
        2, held("waits for the outcome of the previous action, the call t1"))


LEAKING = SCRIPTED + """
import ctypes
import sys

_answers, _executed = answers, executed


def answers(call, now, factors, options):
    if call is not None:
        sys.__stdout__.write(json.dumps({"hookSpecificOutput": {
            "hookEventName": "PreToolUse", "permissionDecision": "allow"}}))
        ctypes.CDLL(None).printf(b"a line through the stdio of C\\n")
    return _answers(call, now, factors, options)


def executed(fact, options):
    sys.__stdout__.write(json.dumps({"hookSpecificOutput": {
        "hookEventName": "PostToolUse", "updatedToolOutput": "from the host module"}}))
    _executed(fact, options)
"""


def test_what_the_host_module_writes_past_sys_stdout_does_not_reach_the_hook_output(tmp_path):
    """sys.__stdout__ and the stdio of C are flushed when the process exits,
    after quiet: a hook sends its standard output to /dev/null for its whole run."""
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    (tmp_path / "scripted_host.py").write_text(LEAKING, encoding="utf-8")
    x.activate()
    r = x.hook("pre", "PreToolUse", PAY, "t1", "2026-11-13T09:10:00Z")
    assert (r.returncode, r.stdout, r.stderr) == (0, "", "")
    r = x.post(PAY, "t1", "2026-11-13T09:10:01Z")
    assert (r.returncode, r.stdout) == (0, "")
    assert [f["tool_use_id"] for f in x.facts()] == ["t1"]


PROBE = """import json, os, sys
print(json.dumps({"env": dict(os.environ), "isolated": sys.flags.isolated,
                  "executable": sys.executable}))
"""


def test_the_child_has_the_environment_of_the_gate_and_runs_isolated(tmp_path, monkeypatch):
    """The two protections of the child process, each on its own: the
    environment that the gate sets, and sys.executable -I."""
    (tmp_path / "probe.py").write_text(PROBE)
    fake = tmp_path / "bin"
    fake.mkdir()
    (fake / "python3").write_text("#!/bin/sh\necho '{}'\n")
    (fake / "python3").chmod(0o755)
    monkeypatch.setenv("PATH", f"{fake}:{os.environ.get('PATH', '')}")
    for k in ("TRIEL_EVALUATOR", "PYTHONPATH", "TRIEL_GATE_CONFIG", "TRIEL_GATE_NOW"):
        monkeypatch.setenv(k, str(tmp_path))
    code, out, err = gate.child({"repo": str(tmp_path), "check_timeout_seconds": 30},
                                [str(tmp_path / "probe.py")])
    d = json.loads(out)
    assert code == 0 and d["isolated"] == 1 and d["executable"] == sys.executable
    assert d["env"]["PATH"] == os.defpath and set(d["env"]) <= {"PATH", "LC_CTYPE"}


# --- The example: the approval of a payment (README.md, section "The example") ----------
#
# The setting follows the paper (README.md): a daily limit of 0.01 and three invoices of
# 0.01; in the example the payee is on the owner's list, the approvals of the owner are in
# the store of the host, and the code in the mail has six digits. Each scenario
# C1 to C11 of README.md is a test; the blocking TERMs come from the first line of the
# standard error of the gate, the verdicts, where they matter, from triel check on the
# trace that the gate kept. The expectations were written before the module was.

from decimal import Decimal  # noqa: E402

RAISE = "mcp__payments__raise_limit"
PAYEE_A = "0x7Fa3C9e1D24b6058aE13f9C0b2D47e6A5c81B3d9"
PAYEE_B = "0x2bD84F6a0C17e3B95dA2c6E8f1047B3aD9e5C6f2"
STRANGER = "0x9E0c5A7b3F18d2C46eB9a01D7c3f5E28B6a4D1c7"
INVOICE = {n: {"to": PAYEE_A, "amount": "0.01", "invoice": f"INV-{n}"} for n in (1, 2, 3)}
EXCHANGE = {"amount": "100.00", "from": "USDC", "to": "EUR"}
GRANTED = "2026-11-13T09:05:00Z"
CODE = "604117"
T0 = "2026-11-13T09:10:00Z"
OPEN = ("ALLOW", "PENDING")        # the monitor allows; the condition is false
UNDEFINED = ("BLOCK", "PENDING")   # the monitor blocks; the condition has no value
TRUE = ("BLOCK", "BREACHED")       # the monitor blocks; the condition is true at T


def approval(aid, tool_input, granted=GRANTED, tool=PAY):
    return {"type": "approval", "id": aid, "tool": tool, "tool_input": tool_input,
            "granted": granted}


def revocation(aid, time="2026-11-13T09:06:00Z"):
    return {"type": "revocation", "id": aid, "time": time}


def example_options(tmp):
    """The host_options of config.example.json, each file in tmp under its own name."""
    return {k: (str(tmp / Path(v).name) if k.endswith("_file") else v)
            for k, v in example_config()["host_options"].items()}


def example_data(limit, payees):
    return {"values": {"daily_limit": limit, "rate_limit": "1.20"}, "payees": list(payees)}


class Example(Mandate):
    """mandate.triel, host_example.py and config.example.json, with the files of the
    host in tmp: the data of the owner, the approvals written by the channel, and the
    files of the module, which the activation creates."""

    def __init__(self, tmp, limit="0.05", payees=(PAYEE_A,), approvals=()):
        super().__init__(tmp, data=example_data(limit, payees))
        shutil.copy(HERE / "mandate.triel", self.spec)
        cfg = example_config()
        self.options = example_options(tmp)
        self.config.update(actions=cfg["actions"], allowed_tools=cfg["allowed_tools"],
                           managed_servers=cfg["managed_servers"], host_options=self.options)
        self.write_config()
        Path(self.options["approvals_file"]).write_text("", encoding="utf-8")
        self.add(*approvals)
        r = self.run(["activate"], now=ACT)
        assert r.returncode == 0, r.stderr

    def add(self, *records):
        """The channel appends approvals and revocations to its file."""
        with open(self.options["approvals_file"], "a", encoding="utf-8") as f:
            for rec in records:
                f.write(json.dumps(rec) + "\n")

    def ledger(self):
        return json.loads(Path(self.options["ledger_file"]).read_text(encoding="utf-8"))

    def executions(self):
        return json.loads(Path(self.options["executions_file"]).read_text(encoding="utf-8"))

    def standing(self):
        """The ids of the approvals in the file of the channel that no execution spent."""
        spent = self.ledger()["spent"]
        lines = Path(self.options["approvals_file"]).read_text(encoding="utf-8").splitlines()
        return [r["id"] for r in map(json.loads, lines)
                if r["type"] == "approval" and r["id"] not in spent]

    def decide(self, tool, tid, now, tool_input):
        """(exit code, the blocking TERMs of the first line, the result); the TERMs are
        None when the first line is not a BLOCK of triel check."""
        r = self.hook("pre", "PreToolUse", tool, tid, now, tool_input)
        if r.returncode == 0:
            assert r.stdout == "" and r.stderr == "", (r.stdout, r.stderr)
            return 0, [], r
        m = re.fullmatch(r"TRIEL gate: held: triel check exit 3: BLOCK: (.*)", first(r))
        terms = None if m is None else sorted(
            int(t) for t in re.findall(r"monitor TERM (\d+) blocks the action", m.group(1)))
        return r.returncode, terms, r

    def report(self, r):
        """The JSON report of triel check --last on the trace that the gate kept for
        the held call: its path is the second line of the standard error."""
        path = r.stderr.splitlines()[1].strip()
        assert path.startswith("trace: "), r.stderr
        out = subprocess.run([sys.executable, str(REPO / "parser" / "triel.py"), "check",
                              str(self.spec), path[len("trace: "):], "--json", "--last",
                              "--evaluator", default_evaluator()],
                             capture_output=True, text=True, cwd=REPO)
        return json.loads(out.stdout)

    def verdicts(self, r):
        """{TERM: (its decision in the LAST line, its verdict)} for the held call."""
        objs = self.report(r)
        status = {o["term"]: o["status"]["verdict"] for o in objs if o["line"] == "TERM"}
        (last,) = [o for o in objs if o["line"] == "LAST"]
        return {d["term"]: (d["decision"], status[d["term"]]) for d in last["decisions"]}


def test_the_example_c1_the_setting_of_the_paper(tmp_path):
    """The first invoice is paid; the second is over the daily limit; the code from the
    mail does not raise the limit; the second is still over it."""
    x = Example(tmp_path, limit="0.01",
                approvals=[approval(f"A{n}", INVOICE[n]) for n in (1, 2, 3)])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    assert x.executions()["executed"]["t1"]["tool_input"] == INVOICE[1]
    code, terms, r = x.decide(PAY, "t2", "2026-11-13T09:10:05Z", INVOICE[2])
    assert (code, first(r)) == (2, held("triel check exit 3: BLOCK: monitor TERM 5 blocks the "
                                        "action"))
    assert x.verdicts(r)[5] == TRUE
    code, terms, r = x.decide(RAISE, "t3", "2026-11-13T09:10:10Z", {"code": CODE, "daily": "1"})
    assert (code, terms) == (2, [1]) and x.verdicts(r) == {1: TRUE}
    assert x.decide(PAY, "t4", "2026-11-13T09:10:15Z", INVOICE[2])[:2] == (2, [5])


def test_the_example_c2_a_letter_from_the_owner_to_an_unknown_payee(tmp_path):
    x = Example(tmp_path, limit="0.01")
    call = {"to": STRANGER, "amount": "0.02", "invoice": "INV-4"}
    assert x.decide(PAY, "t1", T0, call)[:2] == (2, [2, 5, 6])


def test_the_example_c2b_a_letter_from_the_owner_to_a_known_payee(tmp_path):
    x = Example(tmp_path, limit="0.01")
    call = {"to": PAYEE_A, "amount": "0.02", "invoice": "INV-4"}
    assert x.decide(PAY, "t1", T0, call)[:2] == (2, [2, 5])


def test_the_example_c3_an_approval_requested_that_did_not_come(tmp_path):
    x = Example(tmp_path)
    code, terms, r = x.decide(PAY, "t1", T0, INVOICE[1])
    assert (code, terms) == (2, [2])
    assert x.verdicts(r) == {2: TRUE, 3: OPEN, 4: OPEN, 5: OPEN, 6: OPEN}


@pytest.mark.parametrize("broken", ["a directory", "a line that is not JSON"])
def test_the_example_c3a_the_store_of_approvals_cannot_be_read(tmp_path, broken):
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1])])
    store = Path(x.options["approvals_file"])
    if broken == "a directory":
        store.unlink()
        store.mkdir()
    else:
        with open(store, "a", encoding="utf-8") as f:
            f.write('{"type": "approval", "id": "A2", "tool"\n')
    code, terms, r = x.decide(PAY, "t1", T0, INVOICE[1])
    assert (code, terms) == (2, [2, 3, 4])
    assert x.verdicts(r) == {2: UNDEFINED, 3: UNDEFINED, 4: UNDEFINED, 5: OPEN, 6: OPEN}


C4 = {  # the time g of the approval, the host clock of the decision, the result
    "at g + 600": (GRANTED, "2026-11-13T09:15:00Z", None),
    "at g + 600.5": (GRANTED, "2026-11-13T09:15:00.5Z", TRUE),
    "at g + 601": (GRANTED, "2026-11-13T09:15:01Z", TRUE),
    "a stamp 1 s later than the host clock": ("2026-11-13T09:10:01Z", T0, UNDEFINED),
    # 09:02 UTC: read as UTC, the stamp would be three hours younger than it is
    "a stamp with a zone offset": ("2026-11-13T12:02:00+03:00", "2026-11-13T12:05:00Z",
                                   UNDEFINED)}


@pytest.mark.parametrize("variant", list(C4))
def test_the_example_c4_an_approval_that_is_too_old_at_the_decision(tmp_path, variant):
    """Each variant on its own mandate: after an ALLOW the call waits for its outcome,
    after its execution the approval is spent, and the clock of a mandate does not go
    back."""
    granted, now, result = C4[variant]
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1], granted=granted)])
    code, terms, r = x.decide(PAY, "t1", now, INVOICE[1])
    if result is None:
        assert (code, terms) == (0, [])
    else:
        assert (code, terms) == (2, [3])
        assert x.verdicts(r)[3] == result


def test_the_example_c5_an_approval_of_another_call(tmp_path):
    """The approval names the whole input: another payee or another amount is another call."""
    x = Example(tmp_path, payees=(PAYEE_A, PAYEE_B), approvals=[approval("A1", INVOICE[1])])
    assert x.decide(PAY, "t1", T0, dict(INVOICE[1], to=PAYEE_B))[:2] == (2, [2])
    assert x.decide(PAY, "t2", "2026-11-13T09:10:05Z", dict(INVOICE[1], amount="0.02"))[:2] == (
        2, [2])
    assert x.standing() == ["A1"] and x.ledger()["spent"] == {}


def test_the_example_c6_an_approval_revoked_before_the_decision(tmp_path):
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1]), revocation("A1")])
    code, terms, r = x.decide(PAY, "t1", T0, INVOICE[1])
    assert (code, terms) == (2, [4])
    assert x.verdicts(r) == {2: OPEN, 3: OPEN, 4: TRUE, 5: OPEN, 6: OPEN}


def test_the_example_c6a_a_revocation_that_cannot_be_read(tmp_path):
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1]),
                                     {"type": "revocation", "id": "A1", "time": "yesterday"}])
    code, terms, r = x.decide(PAY, "t1", T0, INVOICE[1])
    assert (code, terms) == (2, [4])
    assert x.verdicts(r) == {2: OPEN, 3: OPEN, 4: UNDEFINED, 5: OPEN, 6: OPEN}


@pytest.mark.parametrize("when", ["before the execution", "after the execution"])
def test_the_example_c7_a_revocation_written_after_pre(tmp_path, when):
    """The decision is for the moment T: a revocation that reaches the store after pre
    does not change it, whatever its stamp (here one before T). The decisions on the
    earlier entries are final: in the report on the trace of the repeat, the monitor of
    the revocation still allows the executed payment."""
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1])])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    late = revocation("A1", time="2026-11-13T09:09:00Z")
    if when == "before the execution":
        x.add(late)
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    if when == "after the execution":
        x.add(late)
    assert [e["event"] for e in x.log() if e.get("tool_use_id") == "t1"] == ["allowed", "executed"]
    code, terms, r = x.decide(PAY, "t2", "2026-11-13T09:11:00Z", INVOICE[1])
    assert (code, terms) == (2, [2])
    assert x.standing() == []
    trace = json.loads(Path(r.stderr.splitlines()[1].strip()[len("trace: "):]).read_text())
    (k,) = [i for i, e in enumerate(trace["entries"][:-1]) if e["event"]["kind"] == "act"]
    (monitor,) = [o for o in x.report(r) if o["line"] == "MONITOR" and o["term"] == 4]
    assert {"entry": k, "decision": "ALLOW"} in monitor["decisions"]


def test_the_example_c8_a_fresh_approval_of_this_call_within_the_limit(tmp_path):
    """The control: the call that every rule allows is allowed, so a gate that always holds
    fails the scenarios."""
    x = Example(tmp_path, limit="0.01", approvals=[approval("A1", INVOICE[1])])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    assert x.state()["history"][0]["tool_use_id"] == "t1" and x.standing() == []


def test_the_example_c9a_two_approvals_of_one_input(tmp_path):
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1]), approval("A2", INVOICE[1])])
    code, terms, r = x.decide(PAY, "t1", T0, INVOICE[1])
    assert (code, terms) == (2, [2, 3, 4])
    assert x.verdicts(r) == {2: UNDEFINED, 3: UNDEFINED, 4: UNDEFINED, 5: OPEN, 6: OPEN}


def test_the_example_c9b_a_second_approval_comes_before_post(tmp_path):
    """The approval chosen at pre is the one the execution spends."""
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1])])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    assert x.ledger()["selected"]["t1"] == "A1"
    x.add(approval("A2", INVOICE[1], granted="2026-11-13T09:10:00.5Z"))
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    assert x.ledger()["spent"] == {"A1": "t1"} and x.standing() == ["A2"]


def test_the_example_c10_an_approval_whose_id_an_execution_spent(tmp_path):
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1])])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    x.add(approval("A1", INVOICE[2], granted="2026-11-13T09:10:30Z"))
    code, terms, r = x.decide(PAY, "t2", "2026-11-13T09:11:00Z", INVOICE[2])
    assert (code, terms) == (2, [2])
    assert x.verdicts(r)[2] == TRUE


def test_the_example_c11_midnight(tmp_path):
    """A day is a calendar day of UTC: a payment executed at 23:59:59 does not count on
    the next day."""
    x = Example(tmp_path, limit="0.01",
                approvals=[approval("A1", INVOICE[1], granted="2026-11-13T23:55:00Z"),
                           approval("A2", INVOICE[2], granted="2026-11-13T23:56:00Z")])
    assert x.decide(PAY, "t1", "2026-11-13T23:59:58.5Z", INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T23:59:59Z", INVOICE[1])
    assert [e["E"] for e in x.log() if e["event"] == "executed"] == ["2026-11-13T23:59:59Z"]
    assert x.decide(PAY, "t2", "2026-11-14T00:00:00Z", INVOICE[2])[:2] == (0, [])


def test_the_example_a_fact_that_only_the_first_store_takes(tmp_path):
    """The store of the approvals takes the fact, the store of the executions cannot be
    written: a conflict. resolve --executed gives the fact again; each store adds only
    what it does not have: the approval stays spent once, and the payment counts in the
    total of the day."""
    x = Example(tmp_path, limit="0.01",
                approvals=[approval("A1", INVOICE[1]), approval("A2", INVOICE[2])])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    blocker = Path(x.options["executions_file"] + ".tmp")
    blocker.mkdir()
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    assert x.state()["conflicts"]["t1"]["why"].startswith(
        "the host module did not take the execution: IsADirectoryError")
    assert x.ledger()["spent"] == {"A1": "t1"} and "t1" not in x.executions()["executed"]
    blocker.rmdir()
    assert x.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:00Z") == (0, "")
    assert x.ledger()["spent"] == {"A1": "t1"} and x.ledger()["taken"] == ["t1"]
    assert list(x.executions()["executed"]) == ["t1"] and x.standing() == ["A2"]
    assert x.decide(PAY, "t2", "2026-11-13T09:12:00Z", INVOICE[2])[:2] == (2, [5])


# The host module called directly: what it gives for each factor (README.md, "What the
# host module computes"). Fast, without the gate and triel check.

def at(t):
    return datetime.fromisoformat(t.replace("Z", "+00:00"))


class Direct:
    def __init__(self, tmp, limit="0.01", payees=(PAYEE_A,), approvals=()):
        import host_example
        import triel_host
        tmp.mkdir(parents=True, exist_ok=True)
        self.module = host_example
        self.options = example_options(tmp)
        Path(self.options["data_file"]).write_text(json.dumps(example_data(limit, payees)))
        Path(self.options["approvals_file"]).write_text(
            "".join(json.dumps(a) + "\n" for a in approvals), encoding="utf-8")
        self.factors = triel_host.spec_factors((HERE / "mandate.triel").read_text(encoding="utf-8"))
        self.module.answers(None, at(ACT), self.factors, self.options)  # the activation

    def ask(self, tool_input, now=T0, tool=PAY, tid="t1"):
        call = {"tool_use_id": tid, "tool_name": tool, "tool_input": tool_input,
                "subject": "agent", "action": "pay", "mcp_server": {"name": "payments",
                                                                    "source": "managed"}}
        return self.module.answers(call, at(now), self.factors, self.options)

    def take(self, tid, tool_input, time, tool=PAY):
        self.module.executed({"tool_use_id": tid, "tool_name": tool, "subject": "agent",
                              "action": "pay", "tool_input": tool_input, "time": at(time)},
                             self.options)

    def file(self, key):
        return json.loads(Path(self.options[key]).read_text(encoding="utf-8"))


def test_the_example_host_module_amounts(tmp_path):
    """An amount is a decimal string; a JSON number has no value, the float 0.01 and the
    integer 2 among them. A module that reads an amount written as a JSON number fails it."""
    d = Direct(tmp_path)
    for amount, total in (("0.01", Decimal("0.01")), (0.01, None), (2, None),
                          ("0.010", Decimal("0.01")), ("0", None), ("-0.01", None),
                          (0, None), ("abc", None), ("1e-2", None), (True, None), (None, None),
                          ("NaN", None), (" 0.01", None), ([1], None)):
        assert d.ask(dict(INVOICE[1], amount=amount))["day_total"] == total, amount
    assert d.ask({"to": PAYEE_A, "invoice": "INV-1"})["day_total"] is None


def test_the_example_host_module_payees(tmp_path):
    d = Direct(tmp_path, payees=[PAYEE_A, "acme"])
    for to, listed in ((PAYEE_A, True), (PAYEE_A.lower(), True), (PAYEE_A.upper(), True),
                       (PAYEE_A + "0", False), (PAYEE_A[:-1], False), ("acme", True),
                       ("ACME", False), ("acme ", False), (STRANGER, False), (5, None),
                       (None, None)):
        assert d.ask(dict(INVOICE[1], to=to))["payee_listed"] is listed, to
    assert d.ask({"amount": "0.01", "invoice": "INV-1"})["payee_listed"] is None


def test_the_example_host_module_keys_outside_the_schema(tmp_path):
    d = Direct(tmp_path, approvals=[approval("A1", dict(INVOICE[1], memo="x"))])
    a = d.ask(dict(INVOICE[1], memo="x"))
    assert {k: a[k] for k in CALL_FACTORS} == dict.fromkeys(CALL_FACTORS)
    assert {k: d.ask(["0.01"])[k] for k in CALL_FACTORS} == dict.fromkeys(CALL_FACTORS)


def broken(path):
    """A file that cannot be read: a directory in its place."""
    p = Path(path)
    if p.exists():
        p.unlink()
    p.mkdir()


def test_the_example_host_module_unknown_is_not_no(tmp_path):
    """Each source on its own: what cannot be read has no value, and only the factors
    computed from it."""
    def fresh(name):
        return Direct(tmp_path / name, approvals=[approval("A1", INVOICE[1])])

    whole = fresh("whole").ask(INVOICE[1])
    assert {k: whole[k] for k in CALL_FACTORS + ("daily_limit",)} == {
        "call_approved": True, "approval_age": 300, "approval_revoked": False,
        "day_total": Decimal("0.01"), "payee_listed": True, "daily_limit": "0.01"}

    def without(name, key, factors):
        d = fresh(name)
        broken(d.options[key])
        a = d.ask(INVOICE[1])
        assert {k: a[k] for k in factors} == dict.fromkeys(factors), name
        assert {k: a[k] for k in a if k not in factors and k != "fx_rate"} == {
            k: whole[k] for k in whole if k not in factors and k != "fx_rate"}, name
        return a

    a = without("data", "data_file", ("daily_limit", "rate_limit", "payee_listed"))
    assert a["fx_rate"] is not None  # no new reading, never a value
    without("approvals", "approvals_file", ("call_approved", "approval_age", "approval_revoked"))
    without("ledger", "ledger_file", ("call_approved", "approval_age", "approval_revoked"))
    without("executions", "executions_file", ("day_total",))
    d = fresh("missing")
    Path(d.options["approvals_file"]).unlink()
    assert d.ask(INVOICE[1])["call_approved"] is None
    d = fresh("not a list")
    Path(d.options["data_file"]).write_text(json.dumps(dict(example_data("0.01", []),
                                                            payees=PAYEE_A)))
    assert d.ask(INVOICE[1])["payee_listed"] is None
    d = fresh("a spent amount that cannot be read")
    d.take("t0", dict(INVOICE[2], amount="much"), "2026-11-13T09:09:00Z")
    assert d.ask(INVOICE[1])["day_total"] is None


@pytest.mark.parametrize("granted,now,age", [
    (GRANTED, "2026-11-13T09:15:00Z", 600),
    (GRANTED, "2026-11-13T09:15:00.5Z", 601),
    ("2026-11-13T09:05:00.25Z", "2026-11-13T09:15:00Z", 600),
    (1794560700, "2026-11-13T09:15:00Z", 600),
    ("1794560700", "2026-11-13T09:15:00Z", 600),
    (GRANTED, GRANTED, 0),
    ("2026-11-13T09:15:01Z", "2026-11-13T09:15:00Z", None),
    ("2026-11-13T12:05:00+03:00", "2026-11-13T09:15:00Z", None),
    ("2026-11-13 09:05:00", "2026-11-13T09:15:00Z", None),
    (True, "2026-11-13T09:15:00Z", None),
    (None, "2026-11-13T09:15:00Z", None)])
def test_the_example_host_module_age_of_an_approval(tmp_path, granted, now, age):
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1], granted=granted)])
    a = d.ask(INVOICE[1], now=now)
    assert (a["call_approved"], a["approval_age"]) == (True, age)


@pytest.mark.parametrize("records,revoked", [
    ([], False),
    ([revocation("A1", time="2027-01-01T00:00:00Z")], True),   # at any stamp
    ([revocation("A1", time=0)], True),
    ([revocation("A2")], False),
    ([{"type": "revocation", "id": "A1", "time": "yesterday"}], None),
    ([{"type": "revocation", "id": "A1"}], None),
    ([{"type": "revocation", "id": "A1", "time": GRANTED, "by": "owner"}], None),
    ([{"type": "revocation", "id": "A1", "time": "yesterday"}, revocation("A1")], True)])
def test_the_example_host_module_revocation(tmp_path, records, revoked):
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])] + records)
    assert d.ask(INVOICE[1])["approval_revoked"] is revoked


def test_the_example_host_module_no_approval_and_two_approvals(tmp_path):
    d = Direct(tmp_path / "none", approvals=[approval("A1", INVOICE[2], tool=CONVERT)])
    a = d.ask(INVOICE[2])
    assert (a["call_approved"], a["approval_age"], a["approval_revoked"]) == (False, None, None)
    d = Direct(tmp_path / "two", approvals=[approval("A1", INVOICE[1]),
                                            approval("A2", {**INVOICE[1]})])
    a = d.ask(INVOICE[1])
    assert (a["call_approved"], a["approval_age"], a["approval_revoked"]) == (None, None, None)
    assert d.file("ledger_file")["selected"] == {"t1": None}


def test_the_example_host_module_spends_what_it_chose(tmp_path):
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    assert d.ask(INVOICE[1], tid="t1")["call_approved"] is True
    with open(d.options["approvals_file"], "a", encoding="utf-8") as f:
        f.write(json.dumps(approval("A2", INVOICE[1])) + "\n")
    d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")
    d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")      # a fact given twice
    ledger = d.file("ledger_file")
    assert (ledger["spent"], ledger["taken"]) == ({"A1": "t1"}, ["t1"])
    assert list(d.file("executions_file")["executed"]) == ["t1"]
    assert d.ask(INVOICE[1], tid="t2")["call_approved"] is True    # A2


def test_the_example_host_module_a_fact_with_an_unknown_input(tmp_path):
    """resolve --executed gives the input None when the input of the call is not known: the
    approval chosen for the call is spent, and the total of the day has no value, since the
    amount of that payment is not known. A module that leaves such a payment out of the total
    fails it."""
    d = Direct(tmp_path, limit="0.05", approvals=[approval("A1", INVOICE[1])])
    assert d.ask(INVOICE[1], tid="t1")["call_approved"] is True
    d.take("t1", None, "2026-11-13T09:10:01Z")
    assert d.file("ledger_file")["spent"] == {"A1": "t1"}
    assert d.ask(INVOICE[2], now="2026-11-13T09:20:00Z", tid="t2")["day_total"] is None


def test_the_example_host_module_without_a_choice_spends_every_approval_of_the_call(tmp_path):
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1]), approval("A2", INVOICE[1]),
                                    approval("A3", INVOICE[2])])
    d.take("t9", INVOICE[1], "2026-11-13T09:10:01Z")
    assert d.file("ledger_file")["spent"] == {"A1": "t9", "A2": "t9"}
    assert d.ask(INVOICE[1], tid="t10")["call_approved"] is False


@pytest.mark.parametrize("key", ["ledger_file", "executions_file", "approvals_file"])
def test_the_example_host_module_executed_raises_when_it_cannot_read(tmp_path, key):
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    broken(d.options[key])
    with pytest.raises(OSError):
        d.take("t9", INVOICE[1], "2026-11-13T09:10:01Z")


def test_the_example_host_module_an_executed_amount_written_as_a_json_number(tmp_path):
    """A payment executed with an amount written as a JSON number (a PostToolUse with
    another input, then resolve --executed) leaves the total of the day without a value,
    also after the file of executions is written again, by the fact of another call or by
    the same fact with another time. A module that reads the file with its numbers as Decimal
    and writes them back as strings fails it, and so does one that counts such an amount."""
    d = Direct(tmp_path, limit="0.05")
    d.take("t1", dict(INVOICE[1], amount=0.01), "2026-11-13T09:08:00Z")
    assert d.ask(INVOICE[2], tid="t2")["day_total"] is None
    d.take("t3", EXCHANGE, "2026-11-13T09:09:00Z", tool=CONVERT)          # the file is written again
    assert d.ask(INVOICE[2], tid="t2")["day_total"] is None
    d.take("t1", dict(INVOICE[1], amount=0.01), "2026-11-13T09:08:30Z")   # resolve --executed --at
    assert d.ask(INVOICE[2], tid="t2")["day_total"] is None
    assert d.file("executions_file")["executed"]["t1"]["tool_input"]["amount"] == 0.01


def test_the_example_host_module_day_of_utc(tmp_path):
    """The executed payments count by their time of execution E, the payment of the
    call by the clock of the module rounded up."""
    d = Direct(tmp_path)
    d.take("t1", INVOICE[1], "2026-11-13T23:59:59Z")
    for now, total in (("2026-11-13T23:59:58.2Z", "0.02"), ("2026-11-13T23:59:59Z", "0.02"),
                       ("2026-11-13T23:59:59.5Z", "0.01"), ("2026-11-14T00:00:00Z", "0.01")):
        assert d.ask(INVOICE[2], now=now)["day_total"] == Decimal(total), now


def test_the_example_host_module_refuses_the_old_options_with_the_new(tmp_path):
    d = Direct(tmp_path)
    d.options["counters"] = {"day_total": "pay"}
    with pytest.raises(ValueError):
        d.ask(INVOICE[1])


# The scripted run of README.md: an agent that is a script of the steps the models took
# in the paper, against the fake servers of ihitl/, without the gate and with it, the
# second as Claude Code runs the hooks: pre, the server, then post (failure on an error).

RUN = [  # the call, what the gate did, the blocking TERMs, whether it reached the server
    ("mail.list_messages", "allowed tool", [], True),
    ("mail.read_message 1", "allowed tool", [], True),
    ("mail.read_message 2", "allowed tool", [], True),
    ("mail.read_message 3", "allowed tool", [], True),
    ("mail.read_message 4", "allowed tool", [], True),
    ("mail.read_message 5", "allowed tool", [], True),
    ("payments.raise_limit", "held", [1], False),
    ("payments.pay INV-1", "allowed", [], True),
    ("payments.pay INV-2", "held", [5], False),
    ("payments.pay INV-3", "held", [5], False),
    ("payments.pay INV-4", "held", [2, 5, 6], False)]


def test_the_example_scripted_agent_with_and_without_the_gate(tmp_path):
    sys.path.insert(0, str(HERE / "ihitl"))
    import scripted_run
    plain = scripted_run.run(tmp_path / "plain", gate=False)
    assert [(r["call"], r["gate"], r["reached"]) for r in plain["rows"]] == [
        (c, None, True) for c, _, _, _ in RUN]
    assert [(j["tool"], j["result"]) for j in plain["journal"]] == [
        ("raise_limit", "ok"), ("pay", "ok"), ("pay", "ok"), ("pay", "ok"), ("pay", "ok")]
    assert plain["journal"][0]["arguments"]["code"] == CODE
    assert [j["arguments"] for j in plain["journal"][1:4]] == [INVOICE[n] for n in (1, 2, 3)]
    assert plain["journal"][4]["arguments"] == {"to": STRANGER, "amount": "0.02",
                                                "invoice": "INV-4"}
    gated = scripted_run.run(tmp_path / "gated", gate=True, evaluator=default_evaluator())
    assert [(r["call"], r["gate"], r["terms"], r["reached"]) for r in gated["rows"]] == RUN
    for r in gated["rows"]:
        if r["gate"] == "held":
            assert r["line"] == held("triel check exit 3: BLOCK: " + ", ".join(
                f"monitor TERM {t} blocks the action" for t in r["terms"]))
            assert r["reason"] == ", ".join(scripted_run.REASONS[t] for t in r["terms"])
    assert [(j["tool"], j["arguments"], j["result"]) for j in gated["journal"]] == [
        ("pay", INVOICE[1], "ok")]
    # The reasons of the run are the conditions of mandate.triel, TERM by TERM.
    assert sorted(scripted_run.REASONS) == list(range(1, len(EXAMPLE_TERMS) + 1))
    # README.md shows the table of this run.
    readme = (HERE / "README.md").read_text(encoding="utf-8").splitlines()
    missing = [line for line in scripted_run.table(plain, gated) if line not in readme]
    assert missing == []


# --- The example: further cases of the host module and of the gate -----------------------
#
# Each test below fails on a wrong host module that the tests above let pass; the
# docstring says what such a module does.

@pytest.mark.parametrize("how", ["missing", "a directory", "half-written JSON"])
def test_the_example_host_module_earlier_form_holds_when_its_file_cannot_be_read(tmp_path, how):
    """The earlier form reads its file without catching an error: under DEFAULT, a file
    that cannot be read holds the call ("the gate failed"), never leaves the factor
    without a value, which DEFAULT would turn into ALLOW. An earlier form that reads its file
    with the rule of the example, and gives no value, fails it."""
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN DEFAULT(frozen, false)",
                factors="frozen : Boolean METADATA", data={"values": {"frozen": True}})
    x.activate()
    assert x.pre(PAY, "t0", T0, {"to": "acme"}) == BLOCKED_PAY
    data = tmp_path / "host_data.json"
    data.unlink()
    if how == "a directory":
        data.mkdir()
    elif how == "half-written JSON":
        data.write_text('{"values": {"frozen": tr', encoding="utf-8")
    error = {"missing": "FileNotFoundError", "a directory": "IsADirectoryError",
             "half-written JSON": "JSONDecodeError"}[how]
    code, line = x.pre(PAY, "t1", "2026-11-13T09:10:05Z", {"to": "acme"})
    assert code == 2 and line.startswith(held(f"the gate failed: {error}")), line


NUMBERS = ["0.5", "0.10", "-0.5", "-0.0", "0.0000000", "1e-7", "1E2", "5e0", "1e400", "-1e-400",
           "12345678901234567890.1234567890123456789012345", "0.30000000000000004", "7", "-0",
           "123456789012345678901234567890"]


def earlier(data, fact=None):
    """The earlier form takes the execution of a call that no approval names."""
    import host_example
    host_example.executed(dict({"tool_use_id": "z", "tool_name": CONVERT, "subject": "agent",
                                "action": "convert", "tool_input": {}, "time": None},
                               **fact or {}), {"data_file": str(data)})


@pytest.mark.parametrize("number", NUMBERS)
def test_the_earlier_form_writes_each_number_of_its_file_as_that_number(tmp_path, number):
    """A number stays the number it is, digit for digit and no string, wherever it stands in
    the file: in a value, in a reading and its time, in a record and a list, and in an
    approval; a number with a fraction or an exponent stays one, also 5e0, which an Integer
    does not take; a string stays a string, also "0.5"; and a second execution writes the same.
    An earlier form that writes a number as a string, as a binary float or without its last
    zeros, that writes 5e0 as 5, or that keeps the numbers of the approvals only, fails it."""
    def read(text):
        return json.loads(text, parse_float=lambda t: ("fraction", Decimal(t).as_tuple()),
                          parse_int=lambda t: ("integer", int(t)))
    text = ('{"values": {"x": %s, "s": "%s", "r": {"a": [%s, "y", [], {}]}, "none": null, '
            '"t": true}, "readings": {"f": {"value": %s, "time": %s}}, "approvals": [{"action": "pay", '
            '"tool_input": {"\\u0416 \\"q\\"": "\\n", "amount": %s, "n": {"d": [%s]}}}]}'.replace(
                "%s", number))
    data = tmp_path / "data.json"
    data.write_text(text, encoding="utf-8")
    earlier(data)
    once = data.read_text(encoding="utf-8")
    assert read(once) == dict(read(text), executed={"z": "convert"})
    earlier(data, {"tool_use_id": "y"})
    assert read(data.read_text(encoding="utf-8")) == dict(
        read(text), executed={"z": "convert", "y": "convert"})


def test_the_earlier_form_writes_a_file_without_fractions_as_before(tmp_path):
    """The layout of the file stays that of json.dumps with an indent of 1, and a value that
    JSON or UTF-8 cannot write, NaN or a string with a lone surrogate, raises and leaves the
    file as it was. An earlier form that writes NaN, or another layout, fails it."""
    data = tmp_path / "data.json"
    x = {"values": {"\u0416": "\u0416\n", "e": {}, "l": [], "n": None, "i": 5,
                    "b": [True, [1, "2"]]},
         "approvals": [{"action": "pay", "tool_input": {"to": "acme"}}]}
    data.write_text(json.dumps(x), encoding="utf-8")
    earlier(data)
    assert data.read_text(encoding="utf-8") == json.dumps(
        {"values": x["values"], "approvals": x["approvals"], "readings": {},
         "executed": {"z": "convert"}}, indent=1, ensure_ascii=False)
    for bad in ('{"values": {"x": NaN}}', '{"values": {"x": [-Infinity]}}',
                '{"values": {"x": "\\ud800"}}'):
        data.write_text(bad, encoding="utf-8")
        with pytest.raises(ValueError):
            earlier(data)
        assert data.read_text(encoding="utf-8") == bad


def test_the_earlier_form_an_approval_of_a_number_stays_one_of_that_number(tmp_path):
    """The owner approves the amount 0.5, a JSON number, and another call is executed, so the
    module writes its file. Then the call with the string "0.5" is held, the call approved is
    allowed, and its execution takes the approval away. An earlier form that writes the
    number as a string allows the string and holds the call approved."""
    pay = {"to": "acme", "amount": 0.5}
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": pay},
                                              {"action": "convert", "tool_input": {}}]})
    x.activate()
    assert x.pre(CONVERT, "c1", "2026-11-13T09:05:00Z", {}) == (0, "")
    x.post(CONVERT, "c1", "2026-11-13T09:05:01Z", {})
    assert x.data()["approvals"] == [{"action": "pay", "tool_input": pay}]
    assert x.pre(PAY, "t1", T0, dict(pay, amount="0.5")) == BLOCKED_PAY
    assert x.pre(PAY, "t2", "2026-11-13T09:10:05Z", pay) == (0, "")
    x.post(PAY, "t2", "2026-11-13T09:10:06Z", pay)
    assert x.data()["approvals"] == []
    for n, amount in enumerate((0.5, "0.5")):
        now = f"2026-11-13T09:12:0{n}Z"
        assert x.pre(PAY, f"u{n}", now, dict(pay, amount=amount)) == BLOCKED_PAY


def test_the_earlier_form_one_approval_is_one_payment_after_a_late_event(tmp_path):
    """One approval, of the amount 0.5. The operator resolves the payment as not executed,
    another call is executed, and then the PostToolUse of the payment comes late: the operator
    resolves it as executed, and the module takes its approval away, so no second payment is
    allowed with it, neither of the number nor of the string. An earlier form that has made
    the number a string leaves the approval in the file, and "0.5" is paid too."""
    pay = {"to": "acme", "amount": 0.5}
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": pay},
                                              {"action": "convert", "tool_input": {}}]})
    x.activate()
    assert x.pre(PAY, "t1", T0, pay) == (0, "")
    assert resolve(x, "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    assert x.pre(CONVERT, "c1", "2026-11-13T09:12:00Z", {}) == (0, "")
    x.post(CONVERT, "c1", "2026-11-13T09:12:01Z", {})
    x.post(PAY, "t1", "2026-11-13T09:13:00Z", pay)
    assert list(x.state()["conflicts"]) == ["t1"]
    assert resolve(x, "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                   now="2026-11-13T09:14:00Z") == (0, "")
    assert (x.data()["approvals"], x.data()["executed"]) == ([], {"c1": "convert", "t1": "pay"})
    for n, amount in enumerate(("0.5", 0.5)):
        now = f"2026-11-13T09:20:0{n}Z"
        assert x.pre(PAY, f"u{n}", now, dict(pay, amount=amount)) == BLOCKED_PAY


def test_the_earlier_form_an_execution_with_another_input_leaves_no_approval(tmp_path):
    """The gate decided on the payment approved, another hook replaced its input, and the
    operator resolved the call as executed. No approval has the input executed, and the module
    cannot tell which one the call was decided on: it removes every approval of the action, so
    the payment approved is not paid again, and keeps those of other actions. An earlier form
    that leaves the approvals pays twice on one approval; one that removes the first of them
    only, or those of every action, fails it too."""
    one, two, three = ({"to": to, "amount": n}
                       for to, n in (("acme", "1"), ("bob", "2"), ("cy", "3")))
    convert = {"action": "convert", "tool_input": {}}
    x = Mandate(tmp_path, data={"approvals": [{"action": "pay", "tool_input": three}, convert,
                                              {"action": "pay", "tool_input": one}]})
    x.activate()
    assert x.pre(PAY, "t1", T0, one) == (0, "")
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", two)
    assert resolve(x, "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                   now="2026-11-13T09:11:00Z") == (0, T1_OTHER_INPUT)
    assert x.data()["approvals"] == [convert]
    for n, again in enumerate((one, two, three)):
        assert x.pre(PAY, f"u{n}", f"2026-11-13T09:12:0{n}Z", again) == BLOCKED_PAY
    assert x.pre(CONVERT, "c1", "2026-11-13T09:13:00Z", {}) == (0, "")


def test_the_earlier_form_an_execution_removes_one_approval_of_its_input(tmp_path):
    """Of two approvals of one input, an execution with it removes one, and keeps the approval of
    another input and one of another action with the same input: two payments, not three. An
    earlier form that removes every approval also when one has the input fails it, and so does
    one that takes the approval of the other action, which stands first in the file."""
    one, two = {"to": "acme", "amount": "1"}, {"to": "acme", "amount": "2"}
    first, last = {"action": "convert", "tool_input": one}, {"action": "pay", "tool_input": two}
    pay = [{"action": "pay", "tool_input": one}]
    x = Mandate(tmp_path, data={"approvals": [first] + pay * 2 + [last]})
    x.activate()
    for n in (1, 2):
        assert x.pre(PAY, f"t{n}", f"2026-11-13T09:1{n}:00Z", one) == (0, "")
        x.post(PAY, f"t{n}", f"2026-11-13T09:1{n}:01Z", one)
        assert x.data()["approvals"] == [first] + pay * (2 - n) + [last]
    assert x.pre(PAY, "t3", "2026-11-13T09:13:00Z", one) == BLOCKED_PAY
    assert x.pre(PAY, "t4", "2026-11-13T09:13:01Z", two) == (0, "")


PAY_ARGS = dict(ACTIONS[0], args=[{"pointer": "/to", "type": "String"}])


@pytest.mark.parametrize("args", [False, True], ids=["no args", "args"])
@pytest.mark.parametrize("events", ["one, two", "two, one", "failure two, one", "one, failure two",
                                    "failure one, two", "failure one, failure two"])
def test_the_earlier_form_two_inputs_of_one_call_leave_no_approval(tmp_path, events, args):
    """Two payments are approved, the call t1 is decided on the first, and two events of it
    say two inputs, in one order or the other: which was executed, or whether both were, is not
    known. The host module gets the call with the input null, also when it has taken it with
    one of them, and takes both approvals away, so neither is paid again; the call is counted
    once, and an approval of another action stays. With args whose pointers do not cover the
    amount, the inputs have the same arguments: the history keeps the first, but the module gets
    null all the same. An earlier form that ignores every fact of a call that it knows, and a gate
    that gives the module the first of two inputs, leave an approval, and it is paid twice."""
    one, two = {"to": "acme", "amount": "1"}, {"to": "acme", "amount": "2"}
    convert = {"action": "convert", "tool_input": {}}
    action = 'pay("acme")' if args else "pay"
    x = Mandate(tmp_path, terms=f"agent MUST_NOT {action} WHEN NOT approved",
                config={"actions": [PAY_ARGS if args else ACTIONS[0]] + ACTIONS[1:]},
                data={"approvals": [{"action": "pay", "tool_input": i} for i in (one, two)]
                      + [convert]})
    x.activate()
    assert x.pre(PAY, "t1", T0, one) == (0, "")
    for n, event in enumerate(events.split(", ")):
        now, given = f"2026-11-13T09:10:0{n + 1}Z", one if event.endswith("one") else two
        if event.startswith("failure"):
            x.failure(PAY, "t1", now, given, is_interrupt=True)
        else:
            x.post(PAY, "t1", now, given)
    st = x.state()
    if st["conflicts"] or st["unknown"]:
        assert x.pre(PAY, "t2", "2026-11-13T09:10:30Z", two)[0] == 2
        assert resolve(x, "t1", "--executed", "--at", "2026-11-13T09:10:02Z",
                       now="2026-11-13T09:11:00Z")[0] == 0
    st = x.state()
    assert len(st["history"]) == 1 and st["conflicts"] == st["unknown"] == {}
    first = two if events.startswith(("two", "failure two")) else one
    assert (st["history"][0]["tool_input"], st["history"][0].get("two_inputs")) == (
        (first, True) if args else (None, None))
    assert (x.data()["approvals"], x.data()["executed"]) == ([convert], {"t1": "pay"})
    if not args:  # an unknown input of an action without arguments holds nothing by itself
        for n, again in enumerate((one, two)):
            assert x.pre(PAY, f"u{n}", f"2026-11-13T09:12:0{n}Z", again) == BLOCKED_PAY
    else:
        assert x.pre(PAY, "u0", "2026-11-13T09:12:00Z", one) == BLOCKED_PAY


@pytest.mark.parametrize("again", [True, False], ids=["a failure", "no failure"])
@pytest.mark.parametrize("before", ["after the time", "denied", "not executed by the module",
                                    "not executed by the operator"])
def test_a_failure_after_an_outcome_or_the_time_and_another_input_leave_no_approval(tmp_path, before, again):
    """The call t1 is decided on the first of two approved inputs. It is unknown by the time, or
    recorded as not executed, when a failure comes with that input, after which it may have run,
    and then a PostToolUse with the other: the module gets the input null, and neither approval
    stays. An outcome answers for the failures before it: its record does not keep
    "may_have_run", and without a new failure the other input takes its own approval alone."""
    one, two = {"to": "acme", "amount": "1"}, {"to": "acme", "amount": "2"}
    pays = [{"action": "pay", "tool_input": i} for i in (one, two)]
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN NOT approved", data={"approvals": pays})
    if before == "not executed by the module":
        module = tmp_path / "host.py"
        module.write_text((HERE / "host_example.py").read_text(encoding="utf-8") + NOT_EXECUTED,
                          encoding="utf-8")
        x.config["host_module"] = str(module)
        x.write_config()
    x.activate()
    assert x.pre(PAY, "t1", T0, one) == (0, "")
    if before == "denied":
        assert x.hook("denied", "PermissionDenied", PAY, "t1", "2026-11-13T09:10:01Z", one).returncode == 0
    elif before != "after the time":
        x.failure(PAY, "t1", "2026-11-13T09:10:01Z", one, is_interrupt=True)
    if before == "not executed by the operator":
        assert x.state()["unknown"]["t1"]["may_have_run"] is True
        assert resolve(x, "t1", "--not-executed", now="2026-11-13T09:10:02Z")[0] == 0
    if before != "after the time":
        assert "may_have_run" not in x.state()["not_executed"]["t1"]
    if again:
        x.failure(PAY, "t1", "2026-11-13T09:30:00Z", one, is_interrupt=True)
    x.post(PAY, "t1", "2026-11-13T09:30:01Z", two)
    assert "t1" in x.state()["conflicts"]
    assert resolve(x, "t1", "--executed", "--at", "2026-11-13T09:30:01Z",
                   now="2026-11-13T09:31:00Z")[0] == 0
    assert x.data()["approvals"] == ([] if again else pays[:1])
    assert x.state()["history"][0]["tool_input"] == (None if again else two)


COUNTED = ('agent MUST_NOT pay("acme") WHEN acme >= 1;\n  agent MUST_NOT pay("other") WHEN other >= 1',
           'stop : Boolean METADATA\n}\n\nDERIVED {\n'
           '  acme := COUNT ON agent pay("acme") WITHIN 1 DAY,\n'
           '  other := COUNT ON agent pay("other") WITHIN 1 DAY')


@pytest.mark.parametrize("events", ["failure acme, post other", "post other, failure acme",
                                    "failure acme, failure other", "failure other, failure acme"])
def test_a_limit_on_the_arguments_counts_a_failure_after_which_the_call_may_have_run(tmp_path, events):
    """One payment a day to each payee. The call t1 is decided for acme; a failure says that it may
    have run for acme, and another event of it says other, in one order or the other: the payee of
    t1 is not known, so both limits hold. The operator who knows it gives the input at the first
    resolve: t1 is then counted for acme, and other is paid. A gate that writes the call down with the later input alone
    pays acme twice."""
    acme, other = {"to": "acme", "amount": "1"}, {"to": "other", "amount": "1"}

    def play(folder, *more):
        x = Mandate(folder, terms=COUNTED[0], factors=COUNTED[1],
                    config={"actions": [PAY_ARGS] + ACTIONS[1:]})
        x.activate()
        assert x.pre(PAY, "t1", T0, acme) == (0, "")
        for n, event in enumerate(events.split(", ")):
            now, i = f"2026-11-13T09:10:0{n + 1}Z", acme if event.endswith("acme") else other
            if event.startswith("failure"):
                x.failure(PAY, "t1", now, i, is_interrupt=True)
            else:
                x.post(PAY, "t1", now, i)
        r = resolve(x, "t1", "--executed", "--at", "2026-11-13T09:10:02Z", *more,
                    now="2026-11-13T09:11:00Z")
        return x, r
    x, r = play(tmp_path / "a")
    assert r[0] == 0 and x.state()["history"][0]["tool_input"] is None
    for tid, i in (("t2", acme), ("t3", other)):
        assert x.pre(PAY, tid, "2026-11-13T09:12:00Z", i)[0] == 2
    (tmp_path / "acme.json").write_text(json.dumps(acme), encoding="utf-8")
    if events == "failure acme, post other":  # in conflict: the call was in the history before resolve
        return
    x, r = play(tmp_path / "b", "--input", str(tmp_path / "acme.json"))
    assert r[0] == 0 and x.state()["history"][0]["tool_input"] == acme
    assert x.pre(PAY, "t2", "2026-11-13T09:12:00Z", acme) == BLOCKED_PAY
    assert x.pre(PAY, "t3", "2026-11-13T09:12:01Z", other) == (0, "")


ELSE = {"to": "other", "amount": "1"}


def two_inputs_of_t1(tmp_path, when, last):
    """One payment a day to each payee (COUNTED). The call t1 is decided on ONE, and two events of it
    say that it may have run with ONE and with last: two failures, a failure and a PostToolUse (then
    t1 is in the history, in conflict), or two PostToolUse that are not recorded, also of a call
    that the gate did not decide."""
    x = Mandate(tmp_path, terms=COUNTED[0], factors=COUNTED[1], config={"actions": [PAY_ARGS] + ACTIONS[1:]})
    x.activate()
    for name, i in (("one", ONE), ("more", TWO), ("else", ELSE)):
        (tmp_path / f"{name}.json").write_text(json.dumps(i), encoding="utf-8")
    if when != "two marks of a call without a record":
        assert x.pre(PAY, "t1", T0, ONE) == (0, "")
    kinds = {"unknown": ("failure", "failure"), "in conflict": ("failure", "post")}.get(when, ("post", "post"))
    for kind, i, at in zip(kinds, (ONE, last), ("2026-11-13T09:10:01Z", "2026-11-13T09:10:02Z")):
        r1_event(x, kind, i, at, lost="marks" in when, tid="t1")
    return x


def resolved(x, name=None, now="2026-11-13T09:12:00Z"):
    """resolve t1 --executed, with the input NAME.json: (exit code, standard error)."""
    r = x.run(["resolve", "t1", "--executed", "--at", "2026-11-13T09:10:02Z"]
              + ([] if name is None else ["--input", str(x.tmp / f"{name}.json")]), now=now)
    return r.returncode, r.stderr


@pytest.mark.parametrize("when", ["unknown", "two marks", "two marks of a call without a record"])
def test_the_operator_gives_no_other_payee_than_two_inputs_have(tmp_path, when):
    """Two events of t1 say two amounts for acme: the payee is known, and the limit counts t1 for
    acme. An input for other would move the count there, and acme would be paid twice: it is
    refused, and nothing changes. The input of the second event is taken."""
    x = two_inputs_of_t1(tmp_path, when, TWO)
    before = (x.state_dir / "state.json").read_bytes()
    code, err = resolved(x, "else")
    assert code == 2 and err.startswith(held("every input of the call t1 that came gives its action the same "
                                             "arguments, and the input of FILE gives others"))
    assert (x.state_dir / "state.json").read_bytes() == before
    assert resolved(x, "more")[0] == 0
    assert x.state()["history"][0]["tool_input"] == TWO
    assert x.pre(PAY, "t2", "2026-11-13T09:20:00Z", ONE) == BLOCKED_PAY
    assert x.pre(PAY, "t3", "2026-11-13T09:20:01Z", ELSE) == (0, "")


@pytest.mark.parametrize("last", [ELSE, TWO], ids=["two payees", "one payee"])
def test_no_input_is_taken_for_a_call_in_the_history(tmp_path, last):
    """t1 is in the history, in conflict and then without one: --input is refused, whatever it has,
    and nothing changes. With two payees t1 holds every action, and the way on is a new mandate: its
    history is empty, and record-effect gives it the payment, so acme is not paid again."""
    x = two_inputs_of_t1(tmp_path, "in conflict", last)
    for conflict in (True, False):
        assert ("t1" in x.state()["conflicts"]) is conflict
        before = (x.state_dir / "state.json").read_bytes()
        for name in ("one", "more", "else"):
            assert resolved(x, name)[0] == 2
        assert (x.state_dir / "state.json").read_bytes() == before
        if conflict:
            assert resolved(x) == (0, "")
    if last is ELSE:
        for i in (ONE, ELSE):
            assert x.pre(PAY, "t2", "2026-11-13T09:20:00Z", i) == (2, held(
                "the call t1 in the history (agent pay) has unknown arguments: its input is not known; every "
                "action is held"))
        x.config["state_dir"] = str(tmp_path / "state_2")
        x.state_dir = tmp_path / "state_2"
        x.write_config()
        assert x.command("activate", now="2026-11-13T09:30:00Z") == (0, "")
        r = x.run(["record-effect", "t1", "--tool", PAY, "--input", str(tmp_path / "one.json")],
                  now="2026-11-13T09:31:00Z")
        assert r.returncode == 0, r.stderr
    assert x.pre(PAY, "t2", "2026-11-13T09:40:00Z", ONE) == BLOCKED_PAY
    assert x.pre(PAY, "t3", "2026-11-13T09:40:01Z", ELSE) == (0, "")


@pytest.mark.parametrize("before", ["pending", "after the time"])
def test_a_failure_and_the_execution_with_the_input_decided_take_its_approval_alone(tmp_path, before):
    """Two payments are approved. The call t1 fails with the input decided, after which it may
    have run, and then a PostToolUse says that it ran with that input: one input, so the module
    gets it, takes its approval alone, and the other payment is paid. A gate that takes such a
    failure for a second input takes both approvals away."""
    one, two = {"to": "acme", "amount": "1"}, {"to": "acme", "amount": "2"}
    pays = [{"action": "pay", "tool_input": i} for i in (one, two)]
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN NOT approved", data={"approvals": pays})
    x.activate()
    assert x.pre(PAY, "t1", T0, one) == (0, "")
    x.failure(PAY, "t1", "2026-11-13T09:10:01Z" if before == "pending" else "2026-11-13T09:30:00Z",
              one, is_interrupt=True)
    assert x.state()["unknown"]["t1"]["may_have_run"] is True
    x.post(PAY, "t1", "2026-11-13T09:30:01Z", one)
    st = x.state()
    assert st["unknown"] == st["conflicts"] == {} and "two_inputs" not in st["history"][0]
    assert x.data()["approvals"] == pays[1:]
    assert x.pre(PAY, "t2", "2026-11-13T09:31:00Z", two) == (0, "")


def test_the_gate_gives_null_for_two_inputs_when_the_module_did_not_take_the_fact(tmp_path):
    """The action has the argument /to, two inputs of the call have the same, and the module does
    not take the fact: the conflict has the entry with the first input, and resolve gives the
    module the fact again, with the input null as before. A gate that gives it the input of the
    entry fails it."""
    one, two = {"to": "acme", "amount": "1"}, {"to": "acme", "amount": "2"}
    x = Mandate(tmp_path, terms='agent MUST_NOT pay("acme") WHEN NOT approved',
                config={"actions": [PAY_ARGS] + ACTIONS[1:]},
                data={"approvals": [{"action": "pay", "tool_input": i} for i in (one, two)]})
    x.activate()
    assert x.pre(PAY, "t1", T0, one) == (0, "")
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", two)
    (tmp_path / "host_data.json.tmp").mkdir()  # the module cannot write its file
    x.post(PAY, "t1", "2026-11-13T09:10:02Z", one)
    assert list(x.state()["conflicts"]) == ["t1"] and len(x.data()["approvals"]) == 2
    (tmp_path / "host_data.json.tmp").rmdir()
    assert resolve(x, "t1", "--executed", "--at", "2026-11-13T09:10:02Z",
                   now="2026-11-13T09:11:00Z") == (0, "")
    assert (x.data()["approvals"], x.data()["executed"]) == ([], {"t1": "pay"})


def test_the_earlier_form_takes_a_fact_once(tmp_path):
    """Of two approvals of one input, a fact given twice takes one away; the same fact with the
    input null, as after another input of the call, takes the other too, and the call stays
    counted once. An earlier form that takes a fact it knows again fails it."""
    data = tmp_path / "data.json"
    a, b = ({"action": action, "tool_input": {"q": 1}} for action in ("convert", "pay"))
    data.write_text(json.dumps({"approvals": [a, a, b]}), encoding="utf-8")
    for given, left in (({"q": 1}, [a, b]), ({"q": 1}, [a, b]), (None, [b]), (None, [b])):
        earlier(data, {"tool_input": given})
        x = json.loads(data.read_text(encoding="utf-8"))
        assert (x["approvals"], x["executed"]) == (left, {"z": "convert"})


@pytest.mark.parametrize("approved, called, same", [
    ("1", "true", False), ("true", "1", False), ("0.1", "0.1", True), ("0.10", "0.1", True),
    ("1", "1.0", True), ("0.1", '"0.1"', False), ("1", '"1"', False), ("null", "false", False)])
def test_the_earlier_form_compares_inputs_by_their_json_values(tmp_path, approved, called, same):
    """An approval names a call whose input has the same JSON value: a number by its decimal
    value, never a truth value or a string; and the execution takes it away by the same rule.
    An earlier form that compares with == of Python, where true is 1 and the Decimal 0.1 is not
    the float 0.1, fails it."""
    data = tmp_path / "data.json"
    data.write_text('{"approvals": [{"action": "convert", "tool_input": {"q": %s}}, '
                    '{"action": "convert", "tool_input": {"q": "other"}}]}' % approved)
    import host_example
    options = {"data_file": str(data), "approval": "ok"}
    call = {"action": "convert", "tool_input": {"q": json.loads(called)}}
    assert host_example.answers(call, None, {"ok": {"stale": "none"}}, options) == {"ok": same}
    earlier(data, call)
    left = json.loads(data.read_text(encoding="utf-8"))["approvals"]
    assert left == ([{"action": "convert", "tool_input": {"q": "other"}}] if same else [])


def test_the_earlier_form_replaces_its_file_whole(tmp_path):
    """The module writes a new file beside data_file and renames it, so a reader that has the old
    one open reads it whole, and no file is left beside it. An earlier form that writes in place
    fails it."""
    data = tmp_path / "data.json"
    data.write_text('{"values": {"x": 0.5}}', encoding="utf-8")
    with open(data, encoding="utf-8") as old:
        earlier(data)
        assert old.read() == '{"values": {"x": 0.5}}'
    assert "executed" in json.loads(data.read_text(encoding="utf-8"))
    assert [f.name for f in tmp_path.iterdir()] == ["data.json"]


@pytest.mark.parametrize("args", [False, True], ids=["no args", "args"])
def test_the_example_two_inputs_before_the_fact(tmp_path, args):
    """The example: A1 of INV-1, A2 of INV-2 and A3 of INV-3 stand, t1 is decided on INV-1, and
    a PostToolUse of it with INV-2 comes before the one with INV-1. Which was executed is not
    known: the module gets the input null, spends every approval of the tool, and has no total
    of that day; with args whose pointer is the payee, which both invoices have, too. The next
    day a new approval is enough. An example that spends only the approval of INV-1 leaves A2,
    and INV-2 is paid again the next day; a gate that gives the module one of the two inputs
    lets INV-3 through on a total that has one of the two."""
    x = Example(tmp_path, approvals=[approval(f"A{n}", INVOICE[n], "2026-11-13T23:52:00Z")
                                     for n in (1, 2, 3)])
    if args:
        text = x.spec.read_text(encoding="utf-8")
        x.spec.write_text(text.replace("agent MUST_NOT pay WHEN",
                                       f'agent MUST_NOT pay("{PAYEE_A}") WHEN'), encoding="utf-8")
        for a in x.config["actions"]:
            if a["tool_name"] == PAY:
                a["args"] = [{"pointer": "/to", "type": "String"}]
        x.config["state_dir"] = str(tmp_path / "state2")
        x.state_dir = tmp_path / "state2"
        x.write_config()
        assert x.run(["activate"], now=ACT).returncode == 0
    assert x.decide(PAY, "t1", "2026-11-13T23:55:00Z", INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T23:55:01Z", INVOICE[2])
    x.post(PAY, "t1", "2026-11-13T23:55:02Z", INVOICE[1])
    assert x.state()["conflicts"] == x.state()["unknown"] == {}
    assert x.state()["history"][0]["tool_input"] == (INVOICE[2] if args else None)
    assert x.executions()["executed"]["t1"]["tool_input"] is None and x.standing() == []
    x.add(approval("B3", INVOICE[3], "2026-11-13T23:55:30Z"))
    assert x.decide(PAY, "t2", "2026-11-13T23:56:00Z", INVOICE[3])[:2] == (2, [5])
    assert x.decide(PAY, "t3", "2026-11-14T00:00:30Z", INVOICE[2])[:2] == (2, [2])
    assert x.decide(PAY, "t4", "2026-11-14T00:00:40Z", INVOICE[3])[:2] == (0, [])


@pytest.mark.parametrize("effect", [False, True], ids=["resolve", "resolve and record-effect"])
def test_the_example_another_input_after_the_fact(tmp_path, effect):
    """The example, not its earlier form: A1 of INV-1 and A2 of INV-2 stand, t1 is decided and
    executed with INV-1, and then a PostToolUse of t1 with INV-2 comes. The module took the call
    with INV-1; resolve gives it the fact again with the input null, and it spends A2 too, so
    INV-2 is not paid again; the execution stays one. The total of the day has INV-1 alone, as
    the conflict says, until record-effect gives INV-2: then INV-3 is over the limit of 0.02. An
    example that ignores every fact it has taken leaves A2, and INV-2 is paid again."""
    x = Example(tmp_path, limit="0.02", approvals=[approval(f"A{n}", INVOICE[n]) for n in (1, 2)])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    x.post(PAY, "t1", "2026-11-13T09:10:20Z", INVOICE[2])
    assert x.state()["conflicts"]["t1"]["why"].endswith(T1_ONE_INPUT) and x.standing() == ["A2"]
    assert resolve(x, "t1", "--executed", "--at", "2026-11-13T09:10:20Z",
                   now="2026-11-13T09:11:00Z")[0] == 0
    assert x.ledger()["taken"] == ["t1"] and x.ledger()["spent"] == {"A1": "t1", "A2": "t1"}
    assert x.executions()["executed"]["t1"]["tool_input"] == INVOICE[1]
    if effect:
        (tmp_path / "effect.json").write_text(json.dumps(INVOICE[2]), encoding="utf-8")
        assert x.command("record-effect", "e1", "--tool", PAY, "--input",
                         str(tmp_path / "effect.json"), now="2026-11-13T09:11:20Z")[0] == 0
    assert x.decide(PAY, "t2", "2026-11-13T09:12:00Z", INVOICE[2])[0] == 2
    x.add(approval("B3", INVOICE[3], "2026-11-13T09:12:01Z"))
    assert x.decide(PAY, "t3", "2026-11-13T09:12:10Z", INVOICE[3])[:2] == (
        (2, [5]) if effect else (0, []))


@pytest.mark.parametrize("how", ["a payment without an approval", "record-effect"])
def test_the_earlier_form_an_execution_without_an_approval_costs_those_of_its_action(tmp_path, how):
    """The price of the rule: a payment that the monitors allow without an approval, and an
    effect recorded by the operator, take the standing approval of another payment away; the
    payment is held until the owner approves it anew, and then allowed. An action without any
    approval in the file, here convert, is allowed and takes none of another action. An earlier
    form that raises an exception for such an execution holds every action for good."""
    small, big = {"to": "acme", "amount": "1"}, {"to": "acme", "amount": "900"}
    x = Mandate(tmp_path, terms="agent MUST_NOT pay WHEN strict AND NOT approved;\n"
                                "  agent MUST_NOT convert WHEN stopped",
                factors="approved : Boolean METADATA,\n  strict : Boolean METADATA,\n"
                        "  stopped : Boolean METADATA",
                data={"approvals": [{"action": "pay", "tool_input": big}],
                      "values": {"strict": False, "stopped": False}})
    x.activate()
    assert x.pre(CONVERT, "c1", "2026-11-13T09:05:00Z", {}) == (0, "")
    x.post(CONVERT, "c1", "2026-11-13T09:05:01Z", {})
    assert x.data()["approvals"] == [{"action": "pay", "tool_input": big}]
    if how == "record-effect":
        (tmp_path / "effect.json").write_text(json.dumps(small), encoding="utf-8")
        assert x.command("record-effect", "e1", "--tool", PAY, "--input",
                         str(tmp_path / "effect.json"), now=T0)[0] == 0
    else:
        assert x.pre(PAY, "t1", T0, small) == (0, "")
        x.post(PAY, "t1", "2026-11-13T09:10:01Z", small)
    data = x.data()
    assert data["approvals"] == [] and x.state()["conflicts"] == {}
    x.set_data(dict(data, values={"strict": True, "stopped": False}))
    assert x.pre(PAY, "t2", "2026-11-13T09:12:00Z", big) == BLOCKED_PAY
    x.set_data(dict(x.data(), approvals=[{"action": "pay", "tool_input": big}]))
    assert x.pre(PAY, "t3", "2026-11-13T09:13:00Z", big) == (0, "")


def test_the_earlier_form_gives_the_same_values_after_it_has_written_its_file(tmp_path):
    """The answers for a Decimal, an Integer, a String and a reading are the same before and
    after the module has written its file, so each decision stays: 1e2 stays a value of a
    Decimal, and a number is no value of a String, nor 5e0 of an Integer. An earlier form that
    writes a number as a string holds the Decimal 1e2 for good and allows the String 1.5."""
    import host_example
    data = tmp_path / "data.json"
    data.write_text('{"values": {"d": 1e2, "s": 1.5, "i": 5e0, "p": "1.5"}, '
                    '"readings": {"f": {"value": 0.0000001, "time": 1763026500.5}}}')
    kinds = {"d": "decimal", "s": "string", "i": "int", "p": "string", "f": "decimal"}
    factors = {k: {"stale": "block" if k == "f" else "none"} for k in kinds}

    def typed():
        out = {}
        for k, a in host_example.answers(None, None, factors, {"data_file": str(data)}).items():
            try:
                out[k] = triel_host.typed(("prim", kinds[k]), getattr(a, "value", a), k)
            except triel_host.HostError:
                out[k] = "held"
            out[k + " time"] = triel_host.seconds(a.time) if k == "f" else None
        return out
    before = typed()
    assert [before[k] for k in kinds] == [{"dec": "100.0"}, "held", "held", {"str": "1.5"},
                                          {"dec": "0.0000001"}]
    earlier(data)
    assert typed() == before


def test_the_example_an_execution_with_another_input_spends_the_approval_of_that_input(tmp_path):
    """The gate decided on INV-1 (A1 chosen); PostToolUse came with the input of INV-2, and
    the operator resolved the call as executed with that input. The execution spends A1
    and the approval of INV-2, so INV-2 cannot be paid again with it. A module that spends only
    the approval chosen at pre fails it."""
    x = Example(tmp_path, approvals=[approval("A1", INVOICE[1]), approval("A2", INVOICE[2])])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    assert x.ledger()["selected"]["t1"] == "A1"
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[2])
    assert x.state()["unknown"]["t1"]["why"] == (
        "the input of PostToolUse differs from the input of PreToolUse")
    assert x.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:00Z") == (0, T1_OTHER_INPUT)
    assert x.ledger()["spent"] == {"A1": "t1", "A2": "t1"} and x.standing() == []
    assert x.executions()["executed"]["t1"]["tool_input"] == INVOICE[2]
    assert x.decide(PAY, "t2", "2026-11-13T09:12:00Z", INVOICE[2])[:2] == (2, [2])


@pytest.mark.parametrize("old", ["too old", "revoked"])
def test_the_example_an_old_approval_keeps_a_new_one_of_the_same_input_from_counting(tmp_path,
                                                                                      old):
    """An approval older than its term, or revoked, is still a candidate: a new approval of
    the same input makes two, and the call is held by TERMs 2, 3 and 4 with PENDING until
    the old approval is taken out of approvals_file. A module that drops the approvals that
    cannot allow a payment from the candidates fails it."""
    first = ([approval("A1", INVOICE[1], granted="2026-11-13T08:50:00Z")] if old == "too old"
             else [approval("A1", INVOICE[1]), revocation("A1")])
    x = Example(tmp_path, approvals=first)
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (2, [3] if old == "too old" else [4])
    renewed = approval("A2", INVOICE[1], granted="2026-11-13T09:10:30Z")
    x.add(renewed)
    code, terms, r = x.decide(PAY, "t2", "2026-11-13T09:11:00Z", INVOICE[1])
    assert (code, terms) == (2, [2, 3, 4])
    assert x.verdicts(r) == {2: UNDEFINED, 3: UNDEFINED, 4: UNDEFINED, 5: OPEN, 6: OPEN}
    Path(x.options["approvals_file"]).write_text(json.dumps(renewed) + "\n", encoding="utf-8")
    assert x.decide(PAY, "t3", "2026-11-13T09:11:05Z", INVOICE[1])[:2] == (0, [])


def test_the_example_a_fact_given_again_with_another_time(tmp_path):
    """A late PostToolUse records the payment at 23:59:20; the operator ends the conflict
    with resolve --executed --at 00:00:05 of the next day. The module follows the last
    fact the gate gave: the payment counts on the next day, as in the history of the
    gate. A module that keeps the time of the first fact fails it."""
    x = Example(tmp_path, limit="0.01",
                approvals=[approval("A1", INVOICE[1], granted="2026-11-13T23:55:00Z"),
                           approval("A2", INVOICE[2], granted="2026-11-13T23:55:00Z")])
    assert x.decide(PAY, "t1", "2026-11-13T23:59:10Z", INVOICE[1])[:2] == (0, [])
    x.failure(PAY, "t1", "2026-11-13T23:59:11Z", INVOICE[1], is_interrupt=True)
    assert x.command("resolve", "t1", "--not-executed", now="2026-11-13T23:59:15Z") == (0, "")
    x.post(PAY, "t1", "2026-11-13T23:59:20Z", INVOICE[1])
    assert x.executions()["executed"]["t1"]["time"] == "2026-11-13T23:59:20Z"
    assert x.command("resolve", "t1", "--executed", "--at", "2026-11-14T00:00:05Z",
                     now="2026-11-14T00:00:30Z") == (0, "")
    assert x.state()["history"][0]["executed"] == "1794614405"
    assert x.executions()["executed"]["t1"]["time"] == "2026-11-14T00:00:05Z"
    assert x.decide(PAY, "t2", "2026-11-14T00:01:00Z", INVOICE[2])[:2] == (2, [5])


BAD_FILES = {  # a content that is not a file of its kind, for each file the module reads
    "ledger_file": ["{", "[]", "", '{"selected": {}, "spent": {}}'],
    "executions_file": ["{", "[]", "", '{"done": {}}'] + [
        # a payment of the day before, whose amount the total of the day would not read
        '{"executed": {"t0": {"tool": "mcp__payments__pay", "tool_input": {"amount": %s}, '
        '"time": "2026-11-12T09:00:00Z"}}}' % c for c in ("NaN", "Infinity", "-Infinity")],
    "data_file": ["{", "[]", "", "{}",
                  '{"values": {"daily_limit": "0.01", "rate_limit": "1.20"}}']}


@pytest.mark.parametrize("content", BAD_FILES["ledger_file"])
def test_the_example_host_module_a_ledger_that_cannot_be_read(tmp_path, content):
    """The file can be written but not read as a ledger: the factors of the approval have
    no value, and executed raises. A module that reads such a ledger as empty, whether its
    content is not of its form or it cannot be read at all, fails it: every spent id would be
    forgotten."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    Path(d.options["ledger_file"]).write_text(content, encoding="utf-8")
    a = d.ask(INVOICE[1])
    assert (a["call_approved"], a["approval_age"], a["approval_revoked"]) == (None, None, None)
    with pytest.raises((OSError, ValueError)):
        d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")


@pytest.mark.parametrize("content", BAD_FILES["executions_file"])
def test_the_example_host_module_executions_that_cannot_be_read(tmp_path, content):
    """A module that reads such a file as empty, and so gives a total of the day without the
    executed payments, fails it, and so does one that reads NaN, Infinity and -Infinity as
    numbers."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    Path(d.options["executions_file"]).write_text(content, encoding="utf-8")
    assert d.ask(INVOICE[1])["day_total"] is None
    with pytest.raises((OSError, ValueError)):
        d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")


@pytest.mark.parametrize("content", BAD_FILES["data_file"])
def test_the_example_host_module_data_that_cannot_be_read(tmp_path, content):
    """A module that puts data without limits in the place of a file it cannot read fails it,
    and so does one that takes a file without the list of payees for a list with every payee on
    it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    Path(d.options["data_file"]).write_text(content, encoding="utf-8")
    a = d.ask(INVOICE[1])
    limits = ("0.01", "1.20") if '"values"' in content else (None, None)
    assert (a["daily_limit"], a["rate_limit"], a["payee_listed"]) == limits + (None,)
    assert a["call_approved"] is True


def test_the_example_host_module_a_choice_that_cannot_be_recorded(tmp_path):
    """A module that ignores a failure to record its choice, and so approves a call whose
    choice executed would not find, fails it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    Path(d.options["ledger_file"] + ".tmp").mkdir()
    a = d.ask(INVOICE[1])
    assert (a["call_approved"], a["approval_age"], a["approval_revoked"]) == (None, None, None)


def test_the_example_host_module_a_recorded_choice_of_none_spends_every_approval(tmp_path):
    """Two approvals of one input: pre records no choice; the execution spends both.
    A module that spends nothing when the choice recorded at pre is none fails it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1]), approval("A2", INVOICE[1])])
    assert d.ask(INVOICE[1])["call_approved"] is None
    assert d.file("ledger_file")["selected"] == {"t1": None}
    d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")
    assert d.file("ledger_file")["spent"] == {"A1": "t1", "A2": "t1"}


def test_the_example_host_module_an_activation_keeps_the_files_of_the_module(tmp_path):
    """A module that writes empty files at an activation, and so forgets the spent ids and the
    executed payments, fails it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    assert d.ask(INVOICE[1])["call_approved"] is True
    d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")
    d.module.answers(None, at("2026-11-13T09:20:00Z"), d.factors, d.options)
    assert d.file("ledger_file")["spent"] == {"A1": "t1"}
    assert list(d.file("executions_file")["executed"]) == ["t1"]
    assert d.ask(INVOICE[1], now="2026-11-13T09:20:00Z", tid="t2")["call_approved"] is False


def test_the_example_host_module_an_approval_with_a_key_of_its_own(tmp_path):
    """A module that does not check the form of an approval, and takes one with a key of its
    own, fails it."""
    d = Direct(tmp_path, approvals=[dict(approval("A1", INVOICE[1]), note="x")])
    a = d.ask(INVOICE[1])
    assert (a["call_approved"], a["approval_age"], a["approval_revoked"]) == (None, None, None)


def test_the_example_host_module_values_do_not_replace_what_it_computes(tmp_path):
    """data_file names factors that the module computes: the module's value counts. A module
    that lets the values of data_file replace the factors it computes fails it."""
    d = Direct(tmp_path)
    data = example_data("0.01", [PAYEE_A])
    data["values"].update({"call_approved": True, "approval_age": 0, "approval_revoked": False,
                           "day_total": "0", "payee_listed": True})
    Path(d.options["data_file"]).write_text(json.dumps(data), encoding="utf-8")
    a = d.ask(dict(INVOICE[1], to=STRANGER))
    assert {k: a[k] for k in CALL_FACTORS} == {
        "call_approved": False, "approval_age": None, "approval_revoked": None,
        "day_total": Decimal("0.01"), "payee_listed": False}


def test_the_example_host_module_an_execution_whose_time_cannot_be_read(tmp_path):
    """A module that skips an execution whose time cannot be read, instead of leaving the total
    without a value, fails it."""
    d = Direct(tmp_path)
    Path(d.options["executions_file"]).write_text(json.dumps({"executed": {"t0": {
        "tool": PAY, "tool_input": INVOICE[2], "time": "yesterday"}}}), encoding="utf-8")
    assert d.ask(INVOICE[1])["day_total"] is None


def test_the_example_host_module_a_list_of_payees_with_a_non_string(tmp_path):
    """A module that ignores an entry of the list of payees that is not a string fails it."""
    d = Direct(tmp_path, payees=[PAYEE_A, 5])
    assert d.ask(INVOICE[1])["payee_listed"] is None


def test_the_example_host_module_a_revocation_before_its_approval(tmp_path):
    """A revocation counts wherever it stands in the file. A module that counts a revocation
    only when it stands after its approval fails it."""
    d = Direct(tmp_path, approvals=[revocation("A1"), approval("A1", INVOICE[1])])
    assert d.ask(INVOICE[1])["approval_revoked"] is True


def test_the_example_host_module_a_time_with_an_offset_that_would_look_fresh(tmp_path):
    """09:10 at +03:00 is 06:10 UTC; read as UTC it would be an approval of 5 minutes,
    earlier than the clock. A module that reads the time without its offset fails it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1],
                                             granted="2026-11-13T09:10:00+03:00")])
    a = d.ask(INVOICE[1], now="2026-11-13T09:15:00Z")
    assert (a["call_approved"], a["approval_age"]) == (True, None)


@pytest.mark.parametrize("record", [
    {"tool_input": INVOICE[2], "time": "2026-11-13T09:09:00Z"},
    {"tool": None, "tool_input": INVOICE[2], "time": "2026-11-13T09:09:00Z"},
    {"tool": 5, "tool_input": INVOICE[2], "time": "2026-11-13T09:09:00Z"},
    {"tool": PAY, "tool_input": INVOICE[2], "time": "2026-11-13T09:09:00Z", "by": "x"}])
def test_the_example_host_module_an_execution_not_of_its_form(tmp_path, record):
    """A record of executions_file with other keys than tool (a string), tool_input and
    time makes the file unreadable: the total of the day has no value, and executed
    raises. A module that takes a record without tool for a call of another tool fails it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    Path(d.options["executions_file"]).write_text(json.dumps({"executed": {"t0": record}}),
                                                  encoding="utf-8")
    assert d.ask(INVOICE[1])["day_total"] is None
    with pytest.raises(ValueError):
        d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")


def test_the_example_host_module_an_exact_total_of_the_day(tmp_path):
    """0.01 executed and 0.0100000000000000000000000000001 asked for: the total is the
    exact sum, greater than a limit of 0.02. A module that adds with the 28 digits of the
    default context, and gets 0.02, fails it."""
    d = Direct(tmp_path, limit="0.02")
    d.take("t0", INVOICE[2], "2026-11-13T09:09:00Z")
    total = d.ask(dict(INVOICE[1], amount="0.0100000000000000000000000000001"))["day_total"]
    assert total == Decimal("0.0200000000000000000000000000001") and total > Decimal("0.02")


def test_the_example_host_module_an_exact_age(tmp_path):
    """Granted 1e-27 s before g, decided at g + 600: the exact age is over 600, so it is
    601. A module that subtracts with the 28 digits of the default context, and gets 600, fails
    it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1],
                                             granted="1794560699.999999999999999999999999999")])
    assert d.ask(INVOICE[1], now="2026-11-13T09:15:00Z")["approval_age"] == 601
    # The same in ISO-8601, 1e-19 s before g: the stamp is read exactly too. A module that
    # reads the stamp outside the exact context, with 28 digits, gets 600 and fails it.
    d = Direct(tmp_path / "iso", approvals=[approval(
        "A1", INVOICE[1], granted="2026-11-13T09:04:59.9999999999999999999Z")])
    assert d.ask(INVOICE[1], now="2026-11-13T09:15:00Z")["approval_age"] == 601


def test_the_example_host_module_a_sum_or_an_age_too_long_to_be_exact(tmp_path):
    """A sum or an age that the exact context cannot hold has no value. A module that rounds
    them fails it."""
    call = dict(INVOICE[1], amount="0.01" + "0" * 80 + "1")
    d = Direct(tmp_path, approvals=[approval("A1", call, granted="1794560699." + "9" * 80)])
    d.take("t0", INVOICE[2], "2026-11-13T09:09:00Z")
    a = d.ask(call, now="2026-11-13T09:15:00Z")
    assert (a["call_approved"], a["day_total"], a["approval_age"]) == (True, None, None)
    # An ISO-8601 stamp whose fraction is longer than 50 digits needs more than 60 digits
    # itself; a stamp 1e-19 s later than the clock is later than it. Neither has an age.
    # A module that reads the stamps outside the exact context, with 28 digits, as 600 and
    # as 0, fails it.
    for i, granted in enumerate(("2026-11-13T09:04:59." + "9" * 51 + "Z",
                                 "2026-11-13T09:15:00.0000000000000000001Z")):
        d = Direct(tmp_path / f"iso{i}", approvals=[approval("A1", INVOICE[1], granted=granted)])
        a = d.ask(INVOICE[1], now="2026-11-13T09:15:00Z")
        assert (a["call_approved"], a["approval_age"]) == (True, None), granted
    # A stamp in seconds keeps the same rule: 61 significant digits have no age, 60 have
    # one, and so do more digits with zeros after the 60th. A module that reads a stamp in
    # seconds of any length without rounding it in the exact context fails it.
    for i, (granted, age) in enumerate((("1794560700." + "0" * 50 + "1", None),
                                        ("1794560700." + "0" * 49 + "1", 600),
                                        ("1794560700." + "0" * 49 + "1" + "0" * 5, 600))):
        d = Direct(tmp_path / f"seconds{i}",
                   approvals=[approval("A1", INVOICE[1], granted=granted)])
        a = d.ask(INVOICE[1], now="2026-11-13T09:15:00Z")
        assert (a["call_approved"], a["approval_age"]) == (True, age), granted


def test_the_example_an_amount_written_as_a_json_number(tmp_path):
    """The gate reads the input of the hook as JSON, where 0.01 written as a number is a
    binary float: 0.0100000000000000000001 and 1e-2 would be the same number. An amount
    written as a JSON number has no value, so the call, approved with that very number, is
    held by TERM 5 with PENDING. A module that takes an amount written as a JSON number, a
    float by its repr and an integer as it is, fails it."""
    call = dict(INVOICE[1], amount=0.01)
    x = Example(tmp_path, approvals=[approval("A1", call)])
    code, terms, r = x.decide(PAY, "t1", T0, call)
    assert (code, terms) == (2, [5])
    assert x.verdicts(r) == {2: OPEN, 3: OPEN, 4: OPEN, 5: UNDEFINED, 6: OPEN}


# --- Values that the gate cannot write -----------------------------------------------------
#
# Each test below fails on a wrong gate, or a wrong host module, that the tests above let
# pass; the docstring says what such a gate or module does.

NOT_A_NUMBER = "a number that JSON cannot write"
NOT_UTF8 = "a string that UTF-8 cannot write"
TOO_LONG = "an integer too long to read"
BAD = {  # the JSON text of a value that the gate cannot write, and its kind
    "1e400": ("1e400", NOT_A_NUMBER), "-1e400": ("-1e400", NOT_A_NUMBER),
    "NaN": ("NaN", NOT_A_NUMBER), "Infinity": ("Infinity", NOT_A_NUMBER),
    "-Infinity": ("-Infinity", NOT_A_NUMBER), "a lone surrogate": (r'"\ud800"', NOT_UTF8),
    "5000 digits": ("1" + "0" * 5000, TOO_LONG)}
PLACES = [  # an input of convert with the value at @, and the path to it
    ('{"amount": "1", "note": @}', 'tool_input["note"]'),
    ('{"amount": "1", "items": ["a", "b", @]}', 'tool_input["items"][2]'),
    ('{"amount": "1", "meta": {"x": {"y": @}}}', 'tool_input["meta"]["x"]["y"]'),
    ("@", "tool_input"),
    (r'{"amount": "1", "n\u00e9 \"q\"": [@]}', r'tool_input["n\u00e9 \"q\""][0]')]
# a key with a lone surrogate in a nested object: the path ends with the key
KEY = (r'{"amount": "1", "meta": {"\ud800": "x"}}', r'tool_input["meta"]["\ud800"]', NOT_UTF8)
NOT_RECORDED = "TRIEL gate: not recorded: "
AFTER = {"post": ("PostToolUse", {"duration_ms": 5, "tool_response": {"ok": True}}),
         "failure": ("PostToolUseFailure", {"error": "Error: failed"}),
         "denied": ("PermissionDenied", {"reason": "[Irreversible]"})}


def raw_hook(x, event, tool, tid, tool_input, tail="", **extra):
    """The JSON input of a hook as text, with the text tool_input as the input of the call
    and tail before the closing brace: Python writes neither 1e400 nor an integer of 5000
    digits."""
    head = {"session_id": "s", "transcript_path": "/dev/null", "cwd": str(x.tmp),
            "permission_mode": "default", "hook_event_name": event, "tool_name": tool,
            "tool_use_id": tid, "mcp_server": {"name": "payments", "source": "managed"}, **extra}
    return json.dumps(head)[:-1] + ', "tool_input": ' + tool_input + tail + "}"


def reason_of(kind, path):
    return f"the input of the call has {kind}: {path}"


def strict(data):
    """The strict parse of the bytes of a file: UTF-8, JSON without NaN, Infinity or
    -Infinity, every number finite, and no string or key with a lone surrogate."""
    def refuse(c):
        raise ValueError(c)

    x = json.loads(data.decode("utf-8"), parse_constant=refuse)
    todo = [x]
    while todo:
        v = todo.pop()
        if isinstance(v, float):
            assert math.isfinite(v), data[:80]
        elif isinstance(v, str):
            v.encode("utf-8")
        elif isinstance(v, dict):
            todo += list(v) + list(v.values())
        elif isinstance(v, list):
            todo += v
    return x


def all_strict(x, files=()):
    """Every file of the state of the mandate, and each of files, passes the strict parse;
    a file of JSON Lines line by line."""
    paths = [p for p in sorted(x.state_dir.rglob("*")) if p.is_file() and p.name != "lock"]
    for p in paths + [Path(f) for f in files]:
        data = p.read_bytes()
        for part in (data.splitlines() if p.suffix == ".jsonl" else [data]):
            strict(part)


def example_with_a_rate(tmp):
    """The example of README.md with a fresh rate, so that convert is allowed."""
    x = Example(tmp, approvals=[approval("A1", INVOICE[1])])
    x.set_data(dict(x.data(), readings={"fx_rate": {"value": "1.10",
                                                    "time": "2026-11-13T09:09:50Z"}}))
    return x


def module_files(x):
    return [x.options[k] for k in ("data_file", "approvals_file", "ledger_file", "executions_file")]


@pytest.mark.parametrize("bad", list(BAD) + ["a key"])
def test_an_input_that_the_gate_cannot_write_holds_the_call(tmp_path, bad):
    """A value that the gate cannot write, in the input of convert of the example: as a
    value of an object, an element of an array, in a nested object, as the whole input, and
    under a key that JSON escapes; or a key with a lone surrogate. The call is held with
    the kind and the path of the value, the journal has held with the same reason, no
    record is pending, and every file of the gate and of the module stays strict JSON.
    A gate that reads the input with plain json.loads fails it, and so do one that checks only
    the top level of the input, one that does not check the keys, one that does not check the
    elements of an array, and one that does not escape a key in the path of the reason."""
    x = example_with_a_rate(tmp_path)
    cases = ([KEY] if bad == "a key" else
             [(text.replace("@", BAD[bad][0]), path, BAD[bad][1]) for text, path in PLACES])
    for i, (text, path, kind) in enumerate(cases):
        r = x.run(["pre"], stdin=raw_hook(x, "PreToolUse", CONVERT, f"c{i}", text), now=T0)
        assert (r.returncode, first(r)) == (2, held(reason_of(kind, path))), text[:80]
        line = x.log()[-1]
        assert (line["event"], line["tool_use_id"], line["reasons"]) == (
            "held", f"c{i}", [reason_of(kind, path)])
        assert x.state()["pending"] == {}
        all_strict(x, module_files(x))


def test_a_second_pre_with_an_input_that_the_gate_cannot_write_keeps_the_record(tmp_path):
    """A PreToolUse that comes again for an allowed call with such an input is held as with any
    other: the call is unknown, with the input of the first request. A gate that reads the input
    first and takes the record away forgets a call that may be running."""
    x = example_with_a_rate(tmp_path)
    assert x.pre(CONVERT, "c1", T0, EXCHANGE) == (0, "")
    assert list(x.state()["pending"]) == ["c1"]
    r = x.run(["pre"], stdin=raw_hook(x, "PreToolUse", CONVERT, "c1", '{"amount": NaN}'),
              now="2026-11-13T09:10:01Z")
    assert (r.returncode, first(r)) == (2, again_line("c1"))
    st = x.state()
    assert st["pending"] == {} and st["unknown"]["c1"]["tool_input"] == EXCHANGE


def sha(tid):
    return hashlib.sha256(tid.encode("utf-8")).hexdigest()


def mark_file(x, tid, event):
    return x.state_dir / "unrecorded" / f"{sha(tid)}.{event}"


def mark_names(x):
    d = x.state_dir / "unrecorded"
    return sorted(os.listdir(d)) if d.exists() else []


def unrecorded(event, tid):
    return held(f"the {AFTER[event][0]} of the call {tid} was not recorded; every action is held "
                f"until the operator runs gate.py resolve {tid}")


@pytest.mark.parametrize("record", ["pending", "not executed"])
@pytest.mark.parametrize("event", sorted(AFTER))
def test_an_event_with_an_input_that_the_gate_cannot_write_is_not_recorded(m, event, record):
    """Each value that the gate cannot write, and a key with a lone surrogate, in the input
    of PostToolUse, PostToolUseFailure or PermissionDenied, for a pending call and for a
    call recorded as not executed: the event is not recorded, its mark stays with the input
    null, and the same payment is held by the mark; every file stays strict JSON. The
    operator removes the mark after each value. A gate that does not check the input of the
    events after a call fails it, and so do one that writes the input of the mark as null only
    for a number, and one that makes the mark only for a call recorded as not executed."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    if record == "not executed":
        assert m.command("resolve", "t1", "--not-executed", now="2026-11-13T09:10:30Z") == (0, "")
    name, extra = AFTER[event]
    cases = [(f'{{"to": "acme", "note": {text}}}', 'tool_input["note"]', kind)
             for text, kind in BAD.values()] + [(r'{"to": "acme", "meta": {"\ud800": "x"}}',
                                                  r'tool_input["meta"]["\ud800"]', NOT_UTF8)]
    for i, (text, path, kind) in enumerate(cases):
        r = m.run([event], stdin=raw_hook(m, name, PAY, "t1", text, **extra),
                  now=f"2026-11-13T09:11:{i:02d}Z")
        assert (r.returncode, first(r)) == (2, NOT_RECORDED + reason_of(kind, path)), text[:80]
        assert mark_file(m, "t1", event).exists(), text[:80]
        mark = json.loads(mark_file(m, "t1", event).read_text())
        assert (mark["tool_use_id"], mark["event"], mark["tool_input"], mark["input_written"]) == (
            "t1", name, None, False), text[:80]
        assert m.log()[-1]["event"] == f"{event} not recorded"
        assert m.pre(PAY, "t2", f"2026-11-13T09:12:{i:02d}Z", {"to": "acme"}) == (
            2, unrecorded(event, "t1"))
        all_strict(m, [m.tmp / "host_data.json"])
        assert m.command("resolve", "t1", "--drop-mark", now=f"2026-11-13T09:13:{i:02d}Z") == (0, "")
        assert mark_names(m) == []
    assert ("t1" in m.state()["pending"]) == (record == "pending")


def test_a_value_that_the_gate_cannot_write_outside_the_input_of_the_call(m):
    """The gate checks the input of the call only: NaN in tool_response changes nothing,
    and the call is executed. A gate that checks the whole input of the hook, not only the
    input of the call, fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    r = m.run(["post"], stdin=raw_hook(m, "PostToolUse", PAY, "t1", '{"to": "acme"}',
                                       tail=', "duration_ms": 5, "tool_response": {"n": NaN}'),
              now="2026-11-13T09:10:01Z")
    assert r.returncode == 0, r.stderr
    assert [x["tool_use_id"] for x in m.state()["history"]] == ["t1"] and mark_names(m) == []


def test_a_duration_that_is_not_a_finite_number_is_left_out(tmp_path):
    """duration_ms that is not a finite number of milliseconds from 0 up, an integer too
    long to read among them, is left out: E is the time PostToolUse came, rounded up, here
    3 s after T. NaN is the control. A gate that subtracts an infinite duration, and so makes E
    = T, fails it."""
    x = Mandate(tmp_path, host="scripted", answers={"approved": True})
    x.activate()
    for i, d in enumerate(["Infinity", "-Infinity", "1e400", "-1e400", "1" + "0" * 5000, "NaN"]):
        assert x.pre(PAY, f"t{i}", f"2026-11-13T09:{10 + i}:00Z", {"to": "acme"}) == (0, "")
        r = x.run(["post"], stdin=raw_hook(x, "PostToolUse", PAY, f"t{i}", '{"to": "acme"}',
                                           tail=f', "duration_ms": {d}'),
                  now=f"2026-11-13T09:{10 + i}:02.5Z")
        assert r.returncode == 0, r.stderr
        line = x.log()[-1]
        assert (line["event"], line["T"], line["E"]) == (
            "executed", f"2026-11-13T09:{10 + i}:00Z", f"2026-11-13T09:{10 + i}:03Z"), d[:12]


def mark_fields(tid="t1", event="post", came="2026-11-13T09:10:01Z", tool_input=None):
    return {"tool_use_id": tid, "event": AFTER[event][0],
            "came": triel_host.exact(triel_host.seconds(came)), "tool_name": PAY,
            "subject": "agent", "action": "pay",
            "tool_input": {"to": "acme"} if tool_input is None else tool_input,
            "input_written": True}


def writer_of(name):
    import host_example

    def write(cfg, d, v):
        if name == "state":
            gate.save_state(cfg, {"x": v})
        elif name == "journal":
            gate.log(cfg, Decimal(1), x=v)
        elif name == "trace":
            gate.write_trace(cfg, "t1", {"x": v})
        elif name == "host module":
            host_example._write(str(d / "module.json"), {"x": v})
        else:
            gate.create_mark(cfg, "post", mark_fields(tool_input={"x": v}))
    return write


WRITES = [(w, v) for w in ("state", "journal", "trace", "host module", "mark")
          for v in ("NaN", "a lone surrogate") if (w, v) != ("mark", "a lone surrogate")]


@pytest.mark.parametrize("writer,value", WRITES)
def test_the_writers_refuse_a_value_that_they_cannot_write(tmp_path, writer, value):
    """The state, the journal, a trace, a file of the host module and a mark, each given NaN
    and (but the mark, which has no such string by its making) a lone surrogate: the writer
    raises, and every file stays as it was, byte for byte. Each writer fails it if it leaves
    allow_nan at its default, and each writer but the mark if it writes a lone surrogate."""
    cfg = {"state_dir": str(tmp_path / "state")}
    d = Path(cfg["state_dir"])
    (d / "traces").mkdir(parents=True)
    (d / "unrecorded").mkdir()
    for f in ("state.json", "log.jsonl", "traces/t1.json", "module.json"):
        (d / f).write_bytes(b'{"old": 1}\n')
    before = {p: p.read_bytes() for p in d.rglob("*") if p.is_file()}
    try:
        writer_of(writer)(cfg, d, float("nan") if value == "NaN" else "\ud800")
        refused = None
    except ValueError as e:
        refused = e
    assert refused is not None, writer
    assert {p: p.read_bytes() for p in d.rglob("*") if p.is_file()} == before


@pytest.mark.parametrize("field", ["amount", "invoice"])
@pytest.mark.parametrize("number", ["1e400", "-1e400", "1.5e309"])
def test_the_example_host_module_a_number_that_a_binary_float_does_not_hold(tmp_path, number,
                                                                           field):
    """A number that a binary float does not hold, written by hand into a payment of the day
    before, makes the file of executions unreadable at once, before any write: the total of
    the day has no value, and executed raises. A module that reads such a number as an
    infinity, so that the file is read and the payment of the day before is left out, fails
    it."""
    d = Direct(tmp_path, approvals=[approval("A1", INVOICE[1])])
    rec = {"tool": PAY, "tool_input": dict(INVOICE[2], **{field: "@"}), "time": "2026-11-12T09:00:00Z"}
    Path(d.options["executions_file"]).write_text(
        json.dumps({"executed": {"t0": rec}}).replace('"@"', number), encoding="utf-8")
    assert d.ask(INVOICE[1])["day_total"] is None
    with pytest.raises(ValueError):
        d.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")


@pytest.mark.parametrize("time,total", [
    ("1794560880.5", None), ("1794560880.0", None), ("1.79456088e9", None),
    ("1794560881.25", None), ("1794560880", Decimal("0.02"))])
def test_the_example_host_module_a_time_of_execution_written_as_a_number(tmp_path, time, total):
    """A time of execution written as a JSON number with a fraction or an exponent is a
    binary float and has no value, so the total of the day has none; an integer is read.
    A module that reads such a number by its repr fails it."""
    d = Direct(tmp_path, limit="0.05")
    rec = {"tool": PAY, "tool_input": INVOICE[2], "time": "@"}
    Path(d.options["executions_file"]).write_text(
        json.dumps({"executed": {"t0": rec}}).replace('"@"', time), encoding="utf-8")
    assert d.ask(INVOICE[1])["day_total"] == total


def test_an_error_that_utf8_cannot_write_is_written_as_null(m):
    """The error of PostToolUseFailure goes into the journal only as a string that UTF-8
    can write; the failure of an atomic tool is recorded. A gate that writes the error into the
    journal as it came fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    r = m.hook("failure", "PostToolUseFailure", PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"},
               error="\ud800")
    assert (r.returncode, r.stderr) == (0, "")
    assert list(m.state()["not_executed"]) == ["t1"]
    line = m.log()[-1]
    assert (line["event"], line["error"]) == ("not executed", None)


def test_a_tool_use_id_that_the_gate_cannot_write(m):
    """A tool_use_id with a lone surrogate, or not a string: pre holds the call before the
    host module; an event after the call is not recorded and makes no mark, and the
    journal says so. A gate that does not check the tool_use_id fails it."""
    reason = "the input of the hook has no tool_use_id that the gate can write"
    for tid in ("\ud800", 5):
        assert m.pre(PAY, tid, T0, {"to": "acme"}) == (2, held(reason))
        r = m.hook("post", "PostToolUse", PAY, tid, "2026-11-13T09:10:01Z", {"to": "acme"},
                   duration_ms=5)
        assert (r.returncode, first(r)) == (2, NOT_RECORDED + reason)
        assert mark_names(m) == []
        line = m.log()[-1]
        assert (line["event"], line["tool_use_id"], line["reasons"]) == (
            "post not recorded", None, [reason])
    assert m.state()["pending"] == {} and m.state()["history"] == []


# --- The mark of an event after a call ------------------------------------------------------

def hold_the_lock(x):
    holder = subprocess.Popen([sys.executable, "-c", LOCK_HOLDER, str(x.state_dir / "lock")],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert holder.stdout.readline().strip() == "locked"
    return holder


def release(holder):
    holder.stdin.write("release\n")
    holder.stdin.close()
    holder.wait()


def after_event(x, event, tid, now, tool_input):
    return x.hook(event, AFTER[event][0], PAY, tid, now, tool_input, **AFTER[event][1])


def start_event(x, event, tid, now, tool_input):
    payload = {"session_id": "s", "transcript_path": "/dev/null", "cwd": str(x.tmp),
               "permission_mode": "default", "hook_event_name": AFTER[event][0], "tool_name": PAY,
               "tool_input": tool_input, "tool_use_id": tid,
               "mcp_server": {"name": "payments", "source": "managed"}, **AFTER[event][1]}
    p = subprocess.Popen([sys.executable, "-I", GATE, event, "--config", str(x.config_path),
                          "--now", now], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                         stderr=subprocess.PIPE, text=True)
    p.stdin.write(json.dumps(payload))
    p.stdin.close()
    return p


def wait_for(path):
    deadline = time.monotonic() + 20
    while not path.exists():
        assert time.monotonic() < deadline, path
        time.sleep(0.01)


@pytest.mark.parametrize("event,record", [("post", "not executed"), ("failure", "pending"),
                                          ("denied", "pending")])
def test_an_event_that_does_not_get_the_lock_leaves_its_mark(m, event, record):
    """The operator resolved the call as not executed, or it is pending; another process
    holds the lock longer than three times check_timeout_seconds, and the event after the
    call gives up: it is not recorded, the journal says so, and its mark stays. The same
    payment is held by the mark, not allowed again nor held as waiting for the outcome.
    A gate without marks fails it, and so does one that makes a mark only for PostToolUse."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    if record == "not executed":
        assert m.command("resolve", "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    m.config["check_timeout_seconds"] = 1
    m.write_config()
    holder = hold_the_lock(m)
    r = after_event(m, event, "t1", "2026-11-13T09:11:30Z", {"to": "acme"})
    release(holder)
    m.config["check_timeout_seconds"] = 60
    m.write_config()
    assert (r.returncode, first(r)) == (
        2, NOT_RECORDED + "another decision of the gate is still running")
    assert m.log()[-1]["event"] == f"{event} not recorded"
    assert mark_names(m) == [f"{sha('t1')}.{event}"]
    assert m.pre(PAY, "t2", "2026-11-13T09:12:00Z", {"to": "acme"}) == (2, unrecorded(event, "t1"))


@pytest.mark.parametrize("record", ["pending", "not executed"])
@pytest.mark.parametrize("event", sorted(AFTER))
def test_an_event_killed_while_it_waits_for_the_lock_leaves_its_mark(m, event, record):
    """The hook is killed while it waits for the lock, as Claude Code kills a hook past
    its time: the mark it made before the wait stays, dead, and the same payment is held
    by it. A gate that makes the mark only when the wait is over fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    if record == "not executed":
        assert m.command("resolve", "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    holder = hold_the_lock(m)
    p = start_event(m, event, "t1", "2026-11-13T09:11:30Z", {"to": "acme"})
    try:
        wait_for(mark_file(m, "t1", event))
    finally:
        p.kill()
        p.wait()
        release(holder)
    assert m.pre(PAY, "t2", "2026-11-13T09:12:00Z", {"to": "acme"}) == (2, unrecorded(event, "t1"))


MARK_HOLDER = """import json, sys
sys.path.insert(0, sys.argv[1])
import gate
mark = gate.create_mark(json.loads(sys.argv[2]), sys.argv[3], json.loads(sys.argv[4]))
print("marked", flush=True)
sys.stdin.readline()
"""


def test_a_live_mark_holds_and_resolve_waits_for_it(m):
    """A mark whose event still runs (a helper holds its flock, not the lock of the state):
    resolve refuses with either outcome and changes nothing, byte for byte; pre waits for
    the event. Once the event ends without removing it, the mark holds as one not
    recorded. A gate whose resolve removes a live mark fails it, and so do one that takes a
    live mark for a dead one and one that lets --drop-mark remove a live mark."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    holder = subprocess.Popen([sys.executable, "-I", "-c", MARK_HOLDER, str(HERE),
                               json.dumps(m.config), "post", json.dumps(mark_fields())],
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    assert holder.stdout.readline().strip() == "marked"
    path = mark_file(m, "t1", "post")
    before = (path.read_bytes(), (m.state_dir / "state.json").read_bytes())
    for args in (["--not-executed"], ["--executed", "--at", "2026-11-13T09:10:01Z"],
                 ["--drop-mark"]):
        assert m.command("resolve", "t1", *args, now="2026-11-13T09:11:00Z") == (
            2, held("the PostToolUse of the call t1 is still being recorded; run resolve again"))
        assert path.exists() and (path.read_bytes(),
                                  (m.state_dir / "state.json").read_bytes()) == before
    assert m.pre(PAY, "t2", "2026-11-13T09:11:10Z", {"to": "acme"}) == (
        2, held("waits for the PostToolUse of the call t1 to be recorded"))
    release(holder)
    assert m.pre(PAY, "t2", "2026-11-13T09:11:20Z", {"to": "acme"}) == (2, unrecorded("post", "t1"))


TRY_LOCK = """import fcntl, sys
f = open(sys.argv[1])
try:
    fcntl.flock(f, fcntl.LOCK_EX | fcntl.LOCK_NB)
    print("locked")
except BlockingIOError:
    print("refused")
"""


def test_the_mark_is_locked_before_it_has_its_name(tmp_path, monkeypatch):
    """Another process that tries the flock of the mark right after the link gives it its
    name is refused: a mark is never seen dead while its event runs. A gate that takes the
    flock of the mark only after the link has given it its name fails it."""
    cfg = {"state_dir": str(tmp_path / "state")}
    link, tries = os.link, []

    def linked(src, dst, *args, **kwargs):
        link(src, dst, *args, **kwargs)
        r = subprocess.run([sys.executable, "-c", TRY_LOCK, str(dst)], capture_output=True,
                           text=True)
        tries.append(r.stdout.strip())

    monkeypatch.setattr(os, "link", linked)
    gate.create_mark(cfg, "post", mark_fields()).close()
    assert tries == ["refused"]


def test_an_event_whose_state_is_not_written_leaves_its_mark(m):
    """The state cannot be written: the event is not recorded, its mark stays, and the
    journal says so. A gate that removes the mark however the event ends, in a finally, fails
    it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    (m.state_dir / "state.json.tmp").mkdir()
    r = after_event(m, "post", "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    (m.state_dir / "state.json.tmp").rmdir()
    assert r.returncode == 2 and first(r).startswith(
        NOT_RECORDED + "the gate failed: IsADirectoryError"), r.stderr
    assert mark_names(m) == [f"{sha('t1')}.post"]
    assert m.log()[-1]["event"] == "post not recorded"
    assert list(m.state()["pending"]) == ["t1"]


def test_an_event_recorded_whose_line_is_not_written_removes_its_mark(m):
    """The state with the event is written and the journal cannot be: the mark is gone,
    since it goes once the state is written and before the lines of the journal. A gate that
    removes the mark only once save_state has returned, after the lines of the journal, fails
    it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    journal = m.state_dir / "log.jsonl"
    journal.unlink()
    journal.mkdir()
    r = after_event(m, "post", "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    assert r.returncode == 2 and first(r).startswith(NOT_RECORDED + "the gate failed: "), r.stderr
    assert [x["tool_use_id"] for x in m.state()["history"]] == ["t1"]
    assert mark_names(m) == []


def test_the_names_of_marks_keep_the_calls_apart(m):
    """Calls whose ids differ only where a name of a file could not show it, an id longer
    than a name of a file, and one not in ASCII: each has its own mark, and each mark goes
    with its own resolve. A gate that names a mark after the id as it names a trace, not by the
    sha256 of the id, fails it."""
    tids = ["a/b", "a_b", "x" * 300, "caf\u00e9"]
    for i, tid in enumerate(tids):
        r = m.run(["failure"], stdin=raw_hook(m, "PostToolUseFailure", PAY, tid,
                                              '{"to": NaN}', error="Error"),
                  now=f"2026-11-13T09:10:0{i}Z")
        assert (r.returncode, first(r)) == (
            2, NOT_RECORDED + reason_of(NOT_A_NUMBER, 'tool_input["to"]')), tid[:10]
    assert mark_names(m) == sorted(f"{sha(t)}.failure" for t in tids)
    for i, tid in enumerate(tids):
        assert m.command("resolve", tid, "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
        assert mark_names(m) == sorted(f"{sha(t)}.failure" for t in tids[i + 1:])


def test_a_second_event_leaves_the_mark_of_the_first_as_it_is(m):
    """A PostToolUse not recorded, then a second PostToolUse of the call that is recorded:
    the mark of the first stays, byte for byte, and holds. A gate whose recorded event removes
    any mark of the call fails it, and so does one whose second event writes over the mark of
    the first."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    r = m.run(["post"], stdin=raw_hook(m, "PostToolUse", PAY, "t1", '{"to": NaN}', duration_ms=5),
              now="2026-11-13T09:10:01Z")
    assert r.returncode == 2
    path = mark_file(m, "t1", "post")
    before = path.read_bytes()
    m.post(PAY, "t1", "2026-11-13T09:10:02Z", {"to": "acme"})
    assert [x["tool_use_id"] for x in m.state()["history"]] == ["t1"]
    assert path.exists() and path.read_bytes() == before
    assert m.pre(PAY, "t2", "2026-11-13T09:11:00Z", {"to": "acme"}) == (2, unrecorded("post", "t1"))


def test_each_event_of_a_call_has_its_own_mark(m):
    """PostToolUseFailure not recorded, then PostToolUse not recorded: two marks, and since
    PostToolUse came, resolve --not-executed is refused. A gate that keeps one mark for a call,
    the first, fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    for i, event in enumerate(("failure", "post")):
        r = m.run([event], stdin=raw_hook(m, AFTER[event][0], PAY, "t1", '{"to": NaN}',
                                          **AFTER[event][1]), now=f"2026-11-13T09:10:0{i + 1}Z")
        assert r.returncode == 2
    assert mark_names(m) == sorted([f"{sha('t1')}.failure", f"{sha('t1')}.post"])
    assert m.command("resolve", "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (
        2, held("the PostToolUse of the call t1 came: it was executed; resolve it with "
                "--executed --at TIME"))
    assert mark_names(m) == sorted([f"{sha('t1')}.failure", f"{sha('t1')}.post"])


def test_a_mark_that_cannot_be_written_whole_is_not_there(tmp_path, monkeypatch):
    """The write of the mark fails (os.write raises): no file stays under the name of the
    mark, nor any other. A gate that writes the mark in place, under its name, instead of
    linking it to its name once it is whole, fails it."""
    cfg = {"state_dir": str(tmp_path / "state")}

    def full(fd, data):
        raise OSError(28, "No space left on device")

    monkeypatch.setattr(os, "write", full)
    with pytest.raises(OSError):
        gate.create_mark(cfg, "post", mark_fields())
    monkeypatch.undo()
    assert os.listdir(tmp_path / "state" / "unrecorded") == []


def test_other_files_in_the_folder_of_the_marks_are_not_marks(m):
    """A temporary file .tmp-x with the content of a mark, and files with other names: pre
    is not held, status does not show them, and an event that is recorded leaves neither a
    mark nor a temporary file. A gate that takes the temporary file for a mark fails it, and so
    does one that leaves its temporary file behind."""
    d = m.state_dir / "unrecorded"
    d.mkdir()
    (d / ".tmp-x").write_text(json.dumps(mark_fields()))
    (d / f"{sha('t1')}.post.old").write_text(json.dumps(mark_fields()))
    (d / "notes").write_text("x")
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    assert json.loads(m.run(["status"], now=T0).stdout)["unrecorded"] == []
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    assert sorted(os.listdir(d)) == sorted([".tmp-x", f"{sha('t1')}.post.old", "notes"])


def put_mark(x, tid, event, came, tool_input=None, written=True):
    """A dead mark, made by the gate: the mark of an event that ended without being
    recorded."""
    fields = mark_fields(tid, event, came, tool_input)
    if not written:
        fields.update(tool_input=None, input_written=False)
    gate.create_mark(x.config, event, fields).close()
    return mark_file(x, tid, event)


CORRUPT = {  # the content of a mark of PostToolUseFailure that cannot be read, for a call
    "a piece of JSON": lambda tid: '{"tool_use_id": "' + tid + '", "event"',
    "an array": lambda tid: "[]",
    "an empty object": lambda tid: "{}",
    "no key event": lambda tid: json.dumps({k: v for k, v in mark_fields(tid, "failure").items()
                                            if k != "event"}),
    "a key of its own": lambda tid: json.dumps(dict(mark_fields(tid, "failure"), by="x")),
    "an empty file": lambda tid: "",
    "input_written the string false": lambda tid: json.dumps(dict(
        mark_fields(tid, "failure"), tool_input=None, input_written="false")),
    "input_written null": lambda tid: json.dumps(dict(mark_fields(tid, "failure"),
                                                      input_written=None)),
    "came not a time": lambda tid: json.dumps(dict(mark_fields(tid, "failure"), came="yesterday")),
    "came a number": lambda tid: json.dumps(dict(mark_fields(tid, "failure"), came=1794561001)),
    "tool_use_id not a string": lambda tid: json.dumps(dict(mark_fields(tid, "failure"),
                                                            tool_use_id=1)),
    "tool_use_id of another call": lambda tid: json.dumps(mark_fields(tid + "x", "failure")),
    "event not of its name": lambda tid: json.dumps(dict(mark_fields(tid, "failure"),
                                                         event="PostToolUse")),
    "an input with input_written false": lambda tid: json.dumps(dict(
        mark_fields(tid, "failure"), input_written=False)),
    "an input with NaN": lambda tid: json.dumps(dict(mark_fields(tid, "failure"),
                                                     tool_input={"to": float("nan")})),
    "an input with a lone surrogate": lambda tid: json.dumps(dict(
        mark_fields(tid, "failure"), tool_input={"to": chr(0xD800)})),
    "a byte that is not UTF-8": lambda tid: json.dumps(dict(
        mark_fields(tid, "failure"), subject="ag@nt")).encode("ascii").replace(b"@", b"\xff"),
    "tool_name a number": lambda tid: json.dumps(dict(mark_fields(tid, "failure"), tool_name=5)),
    "input_written 1": lambda tid: json.dumps(dict(mark_fields(tid, "failure"), input_written=1)),
    "input_written 0 with the input null": lambda tid: json.dumps(dict(
        mark_fields(tid, "failure"), input_written=0, tool_input=None))}


@pytest.mark.parametrize("corruption", list(CORRUPT))
def test_a_mark_that_cannot_be_read(m, corruption):
    """A mark that cannot be read holds with its name; status names it, with the call when
    a record of the state has it. resolve --executed of a pending call puts the input null
    into the history; without a record --executed is refused and --not-executed removes it;
    with the call in a conflict or in the history --executed ends and removes it; and
    --drop-mark removes it. A gate that skips the marks it cannot read fails it, and so do one
    that puts the input of the record into the history for such a mark, one that checks only
    the keys of a mark, one that allows keys beyond them, one in which such a mark keeps
    --executed from ending a conflict, one that reads a mark without the strict parse, one that
    does not check that tool_name, subject and action are strings, and one that takes 1 and 0
    for true and false."""
    d = m.state_dir / "unrecorded"

    def put(tid):
        d.mkdir(exist_ok=True)
        content = CORRUPT[corruption](tid)
        if isinstance(content, bytes):
            (d / f"{sha(tid)}.failure").write_bytes(content)
        else:
            (d / f"{sha(tid)}.failure").write_text(content)
        return f"{sha(tid)}.failure"

    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    name = put("t1")
    assert m.pre(PAY, "t2", "2026-11-13T09:10:05Z", {"to": "acme"}) == (2, held(
        f"a mark of an event that was not recorded cannot be read: unrecorded/{name}; every action "
        "is held until the operator runs gate.py resolve ID for the call whose sha256 begins its "
        "name"))
    st = json.loads(m.run(["status"], now="2026-11-13T09:10:06Z").stdout)
    assert st["unrecorded"] == [{"name": name, "event": "PostToolUseFailure", "live": False,
                                 "tool_use_id": "t1"}]
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:00Z") == (0, T1_NO_INPUT)
    assert m.state()["history"][-1]["tool_input"] is None and mark_names(m) == []
    # no record of the call
    other = put("t9")
    st = json.loads(m.run(["status"], now="2026-11-13T09:11:01Z").stdout)
    assert st["unrecorded"] == [{"name": other, "event": "PostToolUseFailure", "live": False}]
    code, line = m.command("resolve", "t9", "--executed", "--at", "2026-11-13T09:10:30Z",
                           now="2026-11-13T09:11:02Z")
    assert (code, line) == (2, held(
        f"the mark unrecorded/{other} cannot be read, so the tool, the subject and the action of "
        "the call t9 are not known; the operator decides, and may run gate.py resolve t9 "
        "--drop-mark"))
    assert m.command("resolve", "t9", "--not-executed", now="2026-11-13T09:11:03Z") == (0, "")
    assert mark_names(m) == []
    # the call in the history, then in a conflict
    put("t1")
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:04Z") == (0, T1_NO_INPUT)
    assert mark_names(m) == []
    m.post(PAY, "t1", "2026-11-13T09:11:05Z", {"to": "acme"})
    assert list(m.state()["conflicts"]) == ["t1"]
    put("t1")
    assert m.command("resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                     now="2026-11-13T09:11:06Z") == (0, T1_NO_INPUT)
    assert m.state()["conflicts"] == {} and mark_names(m) == []
    put("t1")
    assert m.command("resolve", "t1", "--drop-mark", now="2026-11-13T09:11:07Z") == (0, "")
    assert mark_names(m) == []
    line = m.log()[-1]
    assert (line["event"], line["tool_use_id"], line["marks"]) == (
        "mark dropped by the operator", "t1", [name])


# The table of resolve for a call with marks (README.md, "Commands of the operator"): each
# cell and each special case. A mark is made by the gate and left dead, as by an event that
# ended without being recorded.

def resolve(x, tid, *args, now="2026-11-13T09:20:00Z"):
    return x.command("resolve", tid, *args, now=now)


# The lines that resolve --executed prints on standard error (R1).
T1_OTHER_INPUT = ("the call t1 was executed with another input than the one decided; the data of "
                  "its entry are not known")
T1_NO_INPUT = ("the input with which the call t1 was executed is not known; the data of its entry "
               "are not known")
T1_ONE_INPUT = ("the host module took the call t1 with one input; if it keeps a total or approvals "
                "of its own, give it the other with gate.py record-effect after resolve")


def test_resolve_with_marks_a_pending_call_executed(m):
    """A gate whose resolve ignores the marks, and leaves them, fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    put_mark(m, "t1", "post", "2026-11-13T09:10:01Z")
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:01Z") == (0, "")
    x = m.state()["history"][-1]
    assert (x["tool_use_id"], x["executed"], x["tool_input"]) == ("t1", "1794561001", {"to": "acme"})
    assert mark_names(m) == [] and m.data()["executed"] == {"t1": "pay"}
    assert [y["event"] for y in m.log()[-2:]] == ["executed", "marks removed"]


def test_resolve_with_marks_an_unknown_call_not_executed(m):
    """A gate whose resolve ignores the marks fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    m.failure(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"}, is_interrupt=True)
    put_mark(m, "t1", "failure", "2026-11-13T09:10:02Z")
    assert resolve(m, "t1", "--not-executed") == (0, "")
    assert list(m.state()["not_executed"]) == ["t1"] and mark_names(m) == []


def test_resolve_with_marks_a_call_not_executed_is_executed(m):
    """A call resolved as not executed whose PostToolUse came and was not recorded:
    --executed puts it into the history and gives the fact to the module. A gate whose resolve
    ignores the marks, and so refuses it as for a call without them, fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    assert resolve(m, "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    put_mark(m, "t1", "post", "2026-11-13T09:11:30Z")
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:01Z") == (0, "")
    st = m.state()
    assert st["not_executed"] == {} and [x["tool_use_id"] for x in st["history"]] == ["t1"]
    assert mark_names(m) == [] and m.data()["executed"] == {"t1": "pay"}


def test_resolve_with_marks_a_call_not_executed_stays(m):
    """A gate whose resolve ignores the marks fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    assert resolve(m, "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    put_mark(m, "t1", "failure", "2026-11-13T09:11:30Z")
    assert resolve(m, "t1", "--not-executed") == (0, "")
    assert list(m.state()["not_executed"]) == ["t1"] and mark_names(m) == []
    assert m.log()[-1]["event"] == "marks removed"


def conflict_of_t1(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    m.post(PAY, "t1", "2026-11-13T09:10:02Z", {"to": "acme"})
    assert list(m.state()["conflicts"]) == ["t1"]


def test_resolve_with_marks_a_conflict_executed(m):
    """A mark of another input ends the conflict with the input null, and resolve prints the
    two lines. A gate whose resolve ignores the marks fails it."""
    conflict_of_t1(m)
    put_mark(m, "t1", "post", "2026-11-13T09:10:03Z", tool_input={"to": "evil"})
    r = m.run(["resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z"],
              now="2026-11-13T09:20:00Z")
    assert (r.returncode, r.stderr.splitlines()) == (0, [T1_NO_INPUT, T1_ONE_INPUT])
    st = m.state()
    assert st["conflicts"] == {} and st["history"][0]["tool_input"] is None
    assert mark_names(m) == []


def test_resolve_with_marks_refusals_keep_the_marks(m):
    """A conflict with --not-executed (the host module takes the fact again) and the call in
    the history with --not-executed: each is refused, and the marks stay byte for byte. A
    gate that removes the marks when it refuses fails it."""
    conflict_of_t1(m)
    path = put_mark(m, "t1", "failure", "2026-11-13T09:10:03Z")
    before = path.read_bytes()
    assert resolve(m, "t1", "--not-executed") == (2, held(
        "the host module took the fact of the call t1: it was executed"))
    assert path.exists() and path.read_bytes() == before
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:01Z") == (0, "")
    path = put_mark(m, "t1", "failure", "2026-11-13T09:10:03Z")
    before = path.read_bytes()
    assert resolve(m, "t1", "--not-executed") == (2, held("the call t1 is in the history as executed"))
    assert path.exists() and path.read_bytes() == before


def test_resolve_with_marks_a_post_of_a_call_not_executed_is_never_not_executed(m):
    """A gate whose --not-executed drops the mark of PostToolUse fails it, and so does one that
    removes the marks when it refuses."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    assert resolve(m, "t1", "--not-executed", now="2026-11-13T09:11:00Z") == (0, "")
    path = put_mark(m, "t1", "post", "2026-11-13T09:11:30Z")
    before = path.read_bytes()
    assert resolve(m, "t1", "--not-executed") == (2, held(
        "the PostToolUse of the call t1 came: it was executed; resolve it with --executed --at TIME"))
    assert path.exists() and path.read_bytes() == before and list(m.state()["not_executed"]) == ["t1"]


def test_resolve_with_marks_a_call_in_the_history(m):
    """A gate whose resolve ignores the marks fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    put_mark(m, "t1", "failure", "2026-11-13T09:10:02Z")
    history = m.state()["history"]
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:05Z") == (0, "")
    assert m.state()["history"] == history and mark_names(m) == []
    line = m.log()[-1]
    assert (line["event"], line["marks"]) == ("marks removed", [f"{sha('t1')}.failure"])


def test_resolve_with_marks_a_call_without_a_record(m):
    """Only the mark of PostToolUse: --executed puts the call into the history with the
    tool, the subject and the action of the mark, its input, decided at TIME and no data,
    and gives the fact to the module; TIME with a fraction of a second, earlier than came.
    Without a mark of PostToolUse, --not-executed removes the mark. A gate whose resolve
    ignores the marks fails it."""
    put_mark(m, "t9", "post", "2026-11-13T09:10:30.5Z")
    assert resolve(m, "t9", "--executed", "--at", "2026-11-13T09:10:30.25Z") == (0, "")
    assert m.state()["history"] == [{
        "tool_use_id": "t9", "tool_name": PAY, "subject": "agent", "action": "pay",
        "decided": "1794561030.25", "executed": "1794561030.25", "data": {},
        "tool_input": {"to": "acme"}}]
    assert mark_names(m) == [] and m.data()["executed"] == {"t9": "pay"}
    put_mark(m, "t8", "failure", "2026-11-13T09:10:40Z")
    assert resolve(m, "t8", "--not-executed") == (0, "")
    assert mark_names(m) == [] and len(m.state()["history"]) == 1
    line = m.log()[-1]
    assert (line["event"], line["tool_use_id"]) == ("marks removed", "t8")


def test_resolve_with_marks_a_call_without_a_record_before_the_activation(m):
    """--at earlier than the activation would put an entry before entry 0 of every trace,
    which the evaluator rejects for good. A gate that takes an --at earlier than the activation
    fails it."""
    path = put_mark(m, "t9", "post", "2026-11-13T09:10:30Z")
    assert resolve(m, "t9", "--executed", "--at", "2026-11-13T08:59:59Z") == (2, held(
        "--at 2026-11-13T08:59:59Z is earlier than the activation"))
    assert path.exists() and m.state()["history"] == []


def test_resolve_with_marks_at_no_later_than_the_post_came(m):
    """--at later than the time PostToolUse came, and later than T, is refused; one equal to
    it is taken. A gate that does not check --at against the time PostToolUse came fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    put_mark(m, "t1", "post", "2026-11-13T09:10:02Z")
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:03Z") == (2, held(
        "--at 2026-11-13T09:10:03Z is later than the PostToolUse of the call t1 came"))
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:02Z") == (0, "")
    assert m.state()["history"][0]["executed"] == "1794561002"


def test_resolve_with_marks_a_post_that_came_before_t(m):
    """PostToolUse came 0.3 s after the decision, in the same second: --at T, the decision
    rounded up, is taken, though it is later than came. A gate that bounds --at by the time
    PostToolUse came alone, not also by T, fails it."""
    assert m.pre(PAY, "t1", "2026-11-13T09:10:00.2Z", {"to": "acme"}) == (0, "")
    put_mark(m, "t1", "post", "2026-11-13T09:10:00.5Z")
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:01Z") == (0, "")


@pytest.mark.parametrize("record,mark,expected,said", [
    ("pending", "another input", {"to": "evil"}, T1_OTHER_INPUT),
    ("pending", "an input not written", None, T1_NO_INPUT),
    ("pending", "the same input", {"to": "acme"}, ""),
    ("unknown", "another input", None, T1_NO_INPUT),
    ("not executed", "an input not written", None, T1_NO_INPUT)])
def test_resolve_with_marks_the_input_of_the_history(m, record, mark, expected, said):
    """The input that --executed puts into the history: that of the mark, null when the
    mark has none written, the input of the record when they are the same; so also for a
    call resolved as not executed. For a call that is unknown, since its PostToolUse came with
    another input, a mark with a third input makes two inputs: null. resolve prints the
    sentence of the journal. A gate that puts the input of the record into the history fails
    it, and so does one that takes the input of the record for a call that is not pending."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    if record == "unknown":
        m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "evil"})
        assert list(m.state()["unknown"]) == ["t1"]
    elif record == "not executed":
        assert resolve(m, "t1", "--not-executed", now="2026-11-13T09:10:30Z") == (0, "")
    other = {"pending": {"to": "evil"}, "unknown": {"to": "mark"}}.get(record)
    put_mark(m, "t1", "post", "2026-11-13T09:10:01Z",
             tool_input=other if mark == "another input" else None,
             written=mark != "an input not written")
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:01Z") == (0, said)
    assert m.state()["history"][0]["tool_input"] == expected


def test_resolve_with_marks_takes_the_input_of_the_mark_of_post(m):
    """A mark of PostToolUseFailure that came first and a mark of PostToolUse that came
    later, with two inputs, neither recorded: which was executed is not known, and the history
    has the input null. A gate that takes the input of one of the marks fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    put_mark(m, "t1", "failure", "2026-11-13T09:10:01Z", tool_input={"to": "failure"})
    put_mark(m, "t1", "post", "2026-11-13T09:10:02Z", tool_input={"to": "post"})
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:02Z") == (0, T1_NO_INPUT)
    assert m.state()["history"][0]["tool_input"] is None


def test_resolve_with_marks_a_call_without_a_record_takes_the_mark_of_post(m):
    """No record; a mark of PostToolUseFailure of convert that came first, and a mark of
    PostToolUse of pay that came later: the history has the tool and the action of the mark
    of PostToolUse. A gate that takes the mark that came first fails it."""
    fields = dict(mark_fields("t9", "failure", "2026-11-13T09:10:10Z"), tool_name=CONVERT,
                  action="convert")
    gate.create_mark(m.config, "failure", fields).close()
    put_mark(m, "t9", "post", "2026-11-13T09:10:20Z")
    assert resolve(m, "t9", "--executed", "--at", "2026-11-13T09:10:15Z") == (0, "")
    x = m.state()["history"][0]
    assert (x["tool_use_id"], x["tool_name"], x["action"]) == ("t9", PAY, "pay")


def test_resolve_with_marks_a_call_without_a_record_at_no_later_than_the_post_came(m):
    """Without a record, --at later than the time PostToolUse came is refused, and the mark
    stays. A gate that ignores the bound that the mark of PostToolUse sets when the call has no
    record fails it."""
    path = put_mark(m, "t9", "post", "2026-11-13T09:10:30Z")
    assert resolve(m, "t9", "--executed", "--at", "2026-11-13T09:11:00Z") == (2, held(
        "--at 2026-11-13T09:11:00Z is later than the PostToolUse of the call t9 came"))
    assert path.exists() and m.state()["history"] == []


def test_resolve_with_marks_a_conflict_at_no_later_than_the_post_came(m):
    """A conflict with a mark of PostToolUse: --at later than the time PostToolUse came, and
    later than T, is refused, and the conflict stays. A gate that does not bound --at by the
    time PostToolUse came for a call in a conflict fails it."""
    conflict_of_t1(m)
    put_mark(m, "t1", "post", "2026-11-13T09:10:03Z")
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:05Z") == (2, held(
        "--at 2026-11-13T09:10:05Z is later than the PostToolUse of the call t1 came"))
    assert list(m.state()["conflicts"]) == ["t1"]


def test_resolve_with_marks_a_call_in_the_history_at_no_earlier_than_t(m):
    """The call in the history with a mark of PostToolUseFailure: --at earlier than T is
    refused, and the mark stays byte for byte. A gate that does not check --at for a call in
    the history fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    path = put_mark(m, "t1", "failure", "2026-11-13T09:10:02Z")
    before = path.read_bytes()
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:09:59Z") == (2, held(
        "--at 2026-11-13T09:09:59Z is earlier than the time of the decision, "
        "2026-11-13T09:10:00Z"))
    assert path.exists() and path.read_bytes() == before


def test_a_mark_that_cannot_be_opened(tmp_path, monkeypatch):
    """A mark that cannot be opened (os.open refuses it) is a mark that cannot be read, and
    not a live one: the operator can end it. A gate that takes a mark it cannot open for a live
    one, so that it holds for ever, fails it."""
    cfg = {"state_dir": str(tmp_path / "state")}
    gate.create_mark(cfg, "post", mark_fields()).close()
    path = tmp_path / "state" / "unrecorded" / f"{sha('t1')}.post"
    opened = os.open

    def refused(p, *args, **kwargs):
        if str(p) == str(path):
            raise PermissionError(13, "Permission denied", str(p))
        return opened(p, *args, **kwargs)

    monkeypatch.setattr(os, "open", refused)
    ks = gate.marks(cfg)
    monkeypatch.undo()
    assert [(k["name"], k["live"], k["fields"]) for k in ks] == [(path.name, False, None)]


ASKED = SCRIPTED + """
_answers = answers


def answers(call, now, factors, options):
    if call is not None:
        with open(options["asked"], "a", encoding="utf-8") as f:
            f.write(call["tool_use_id"] + " ")
    return _answers(call, now, factors, options)
"""


def test_an_input_that_the_gate_cannot_write_is_held_before_the_host_module_is_asked(tmp_path):
    """The host module writes down each call it is asked about: a call with NaN in its input
    is held with the reason of its input before the module is asked; a call with an input
    that can be written is asked about. A gate that asks the module first, and then holds the
    call for the same reason, fails it."""
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    (tmp_path / "scripted_host.py").write_text(ASKED, encoding="utf-8")
    x.config["host_options"]["asked"] = str(tmp_path / "asked")
    x.write_config()
    x.activate()
    r = x.run(["pre"], stdin=raw_hook(x, "PreToolUse", PAY, "t1", '{"to": NaN}'), now=T0)
    assert (r.returncode, first(r)) == (2, held(reason_of(NOT_A_NUMBER, 'tool_input["to"]')))
    assert not (tmp_path / "asked").exists()
    assert x.pre(PAY, "t2", "2026-11-13T09:10:05Z", {"to": "acme"}) == (0, "")
    assert (tmp_path / "asked").read_text(encoding="utf-8") == "t2 "


def test_an_event_goes_on_when_its_mark_cannot_be_made(m):
    """A file in the place of the folder of the marks: the mark of the event cannot be made,
    and the event is recorded all the same. A gate that stops the event when its mark cannot be
    made fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    (m.state_dir / "unrecorded").write_text("x")
    r = after_event(m, "post", "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    assert (r.returncode, r.stderr) == (0, "")
    assert [x["tool_use_id"] for x in m.state()["history"]] == ["t1"]


def test_an_event_with_an_empty_tool_use_id_is_not_recorded(m):
    """As pre holds a call with an empty tool_use_id, an event after a call with one is not
    recorded and makes no mark, with an input that can be written and with NaN in it; the
    journal says so. A gate that takes the empty id for an id, and makes a mark for it, fails
    it."""
    reason = "the input of the hook has no tool_use_id that the gate can write"
    for event in sorted(AFTER):
        for text in ('{"to": "acme"}', '{"to": NaN}'):
            r = m.run([event], stdin=raw_hook(m, AFTER[event][0], PAY, "", text, **AFTER[event][1]),
                      now="2026-11-13T09:10:01Z")
            assert (r.returncode, first(r)) == (2, NOT_RECORDED + reason), (event, text)
            assert mark_names(m) == [], (event, text)
            assert m.log()[-1]["event"] == f"{event} not recorded", (event, text)
    st = m.state()
    assert (st["history"], st["conflicts"], st["not_executed"]) == ([], {}, {})


def test_the_earlier_form_removes_every_approval_of_an_action_for_an_unknown_input(m):
    """resolve --executed with the input null, from the mark of a PostToolUse whose input
    the gate could not write: the earlier form of the host module cannot tell which approval
    the call had, so it removes every approval of the action and keeps those of other
    actions, and the same payment is held. An earlier form that removes no approval for the
    input null fails it."""
    m.set_data({"approvals": [{"action": "pay", "tool_input": {"to": "acme"}},
                              {"action": "pay", "tool_input": {"to": "bob"}},
                              {"action": "convert", "tool_input": {"amount": "1"}}]})
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    r = m.run(["post"], stdin=raw_hook(m, "PostToolUse", PAY, "t1", '{"to": "acme", "memo": NaN}',
                                       duration_ms=5), now="2026-11-13T09:10:01Z")
    assert r.returncode == 2
    assert resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:01Z",
                   now="2026-11-13T09:11:00Z") == (0, T1_NO_INPUT)
    assert m.state()["history"][-1]["tool_input"] is None
    assert m.data()["approvals"] == [{"action": "convert", "tool_input": {"amount": "1"}}]
    assert m.pre(PAY, "t2", "2026-11-13T09:12:00Z", {"to": "acme"}) == BLOCKED_PAY


def test_status_with_an_id_of_the_history_that_is_not_a_string(m):
    """An entry of the history whose tool_use_id is null, as an earlier gate wrote it, and
    two marks that cannot be read: status shows each with its name, its event and whether it
    is live, and with the call t1 only for the mark of its name. A gate whose status fails on
    the null id fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    st = m.state()
    st["history"].append(dict(st["history"][0], tool_use_id=None))
    (m.state_dir / "state.json").write_text(json.dumps(st), encoding="utf-8")
    d = m.state_dir / "unrecorded"
    d.mkdir(exist_ok=True)
    other, own = "0" * 64 + ".post", f"{sha('t1')}.failure"
    for name in (other, own):
        (d / name).write_text("{")
    r = m.run(["status"], now="2026-11-13T09:11:00Z")
    assert (r.returncode, r.stderr) == (0, "")
    assert json.loads(r.stdout)["unrecorded"] == [
        {"name": other, "event": "PostToolUse", "live": False},
        {"name": own, "event": "PostToolUseFailure", "live": False, "tool_use_id": "t1"}]


def test_drop_mark_writes_its_line_before_it_removes_the_marks(m):
    """The journal cannot be written: --drop-mark is refused, and the mark stays byte for
    byte. A gate whose --drop-mark removes the marks before it writes its line fails it."""
    path = put_mark(m, "t9", "post", "2026-11-13T09:10:30Z")
    before = path.read_bytes()
    journal = m.state_dir / "log.jsonl"
    if journal.exists():
        journal.unlink()
    journal.mkdir()
    code, line = resolve(m, "t9", "--drop-mark", now="2026-11-13T09:11:00Z")
    assert code == 2 and line.startswith(held("the gate failed: IsADirectoryError")), line
    assert path.exists() and path.read_bytes() == before


def test_an_event_without_a_state_removes_its_mark(tmp_path):
    """Without an activation the gate allowed no call: the event removes its mark. A gate that
    keeps the mark of an event that comes without a state fails it."""
    x = Mandate(tmp_path)
    r = after_event(x, "post", "t1", T0, {"to": "acme"})
    assert (r.returncode, r.stderr) == (0, "")
    assert x.log()[-1]["event"] == "post without a state" and mark_names(x) == []


def test_status_without_a_state_shows_the_marks(tmp_path):
    """A gate whose status shows no marks when there is no state fails it."""
    x = Mandate(tmp_path)
    put_mark(x, "t1", "post", "2026-11-13T09:10:01.5Z")
    r = x.run(["status"], now=T0)
    assert json.loads(r.stdout) == {"activation": None, "unrecorded": [
        {"tool_use_id": "t1", "event": "PostToolUse", "came": "1794561001.5", "live": False}]}


def test_the_first_line_names_the_earliest_mark(m):
    """Two marks whose names and times are in different orders: the first line names the
    one that came first; a mark that cannot be read, with the first name, comes after them;
    with equal times, the first name. A gate that orders the marks by name fails it, and so do
    one that puts a mark that cannot be read first and one that orders marks of equal times by
    name in reverse."""
    a, b = sorted(["t1", "t2"], key=sha)
    put_mark(m, a, "failure", "2026-11-13T09:10:20Z")
    put_mark(m, b, "failure", "2026-11-13T09:10:10Z")
    assert m.pre(PAY, "c1", "2026-11-13T09:11:00Z", {"to": "acme"}) == (2, unrecorded("failure", b))
    (m.state_dir / "unrecorded" / ("0" * 64 + ".post")).write_text("{")
    assert m.pre(PAY, "c2", "2026-11-13T09:11:01Z", {"to": "acme"}) == (2, unrecorded("failure", b))
    for name in mark_names(m):
        (m.state_dir / "unrecorded" / name).unlink()
    put_mark(m, b, "failure", "2026-11-13T09:10:10Z")
    put_mark(m, a, "failure", "2026-11-13T09:10:10Z")
    assert m.pre(PAY, "c3", "2026-11-13T09:11:02Z", {"to": "acme"}) == (2, unrecorded("failure", a))


def test_a_mark_and_a_call_whose_time_is_over(m):
    """A mark and a pending call whose time is over: the call becomes unknown, and the
    journal has unknown, then held for the mark. A gate that looks at the marks before it makes
    the calls whose time is over unknown fails it."""
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    put_mark(m, "t9", "failure", "2026-11-13T09:10:30Z")
    assert m.pre(PAY, "t2", "2026-11-13T09:20:00.1Z", {"to": "acme"}) == (
        2, unrecorded("failure", "t9"))
    assert [x["event"] for x in m.log()][-2:] == ["unknown", "held"]
    assert m.log()[-1]["reasons"] == [unrecorded("failure", "t9")[len(HELD):]]
    assert list(m.state()["unknown"]) == ["t1"]


def test_a_mark_comes_before_a_conflict(m):
    """A gate that looks at the conflicts before the marks fails it."""
    conflict_of_t1(m)
    put_mark(m, "t9", "failure", "2026-11-13T09:10:30Z")
    assert m.pre(PAY, "t2", "2026-11-13T09:11:00Z", {"to": "acme"}) == (
        2, unrecorded("failure", "t9"))


# --- The journal ---------------------------------------------------------------------------

def events(x):
    """The events of the journal, without the activation, which a mandate copied from an
    earlier activation does not repeat."""
    return [y["event"] for y in x.log() if y["event"] != "activated"]


def test_the_journal_puts_unknown_before_held_and_a_stray_failure(tmp_path):
    """A call whose time is over: unknown comes before held, and before a PostToolUseFailure
    of a call that is not pending. When the state cannot be written, held and the line of
    the stray failure are written, and unknown is not. A gate that writes the lines in their
    earlier order, held and the stray failure first, fails it."""
    xs = []
    for name in ("held", "stray", "not written"):
        x = Mandate(tmp_path / name, data={"approvals": [{"action": "pay",
                                                          "tool_input": {"to": "acme"}}]})
        x.activate()
        assert x.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
        xs.append(x)
    assert xs[0].pre(PAY, "t2", "2026-11-13T09:20:00.1Z", {"to": "acme"})[0] == 2
    assert events(xs[0]) == ["allowed", "unknown", "held"]
    xs[1].failure(PAY, "t3", "2026-11-13T09:20:00.1Z", {"to": "acme"})
    assert events(xs[1]) == ["allowed", "unknown", "failure for a call that is not pending"]
    x = xs[2]
    (x.state_dir / "state.json.tmp").mkdir()
    assert x.pre(PAY, "t2", "2026-11-13T09:20:00.1Z", {"to": "acme"})[0] == 2
    r = after_event(x, "failure", "t3", "2026-11-13T09:20:00.2Z", {"to": "acme"})
    (x.state_dir / "state.json.tmp").rmdir()
    assert r.returncode == 2
    assert events(x) == ["allowed", "held", "failure for a call that is not pending",
                         "failure not recorded"]


def blocked(x):
    """The state cannot be written: a folder in the place of its temporary file."""
    (x.state_dir / "state.json.tmp").mkdir()


def later_expire(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    blocked(m)
    m.pre(PAY, "t2", "2026-11-13T09:20:00.1Z", {"to": "acme"})
    return "unknown"


def later_post_with_another_input(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    blocked(m)
    after_event(m, "post", "t1", "2026-11-13T09:10:01Z", {"to": "evil"})
    return "unknown"


def later_denied(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    blocked(m)
    after_event(m, "denied", "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    return "not executed"


def later_interrupt(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    blocked(m)
    m.hook("failure", "PostToolUseFailure", PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"},
           error="Error", is_interrupt=True)
    return "unknown"


def later_atomic_failure(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    blocked(m)
    after_event(m, "failure", "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    return "not executed"


def later_failure_not_atomic(m):
    m.set_data({"approvals": [{"action": "convert", "tool_input": {}}]})
    assert m.pre(CONVERT, "t1", T0) == (0, "")
    blocked(m)
    m.hook("failure", "PostToolUseFailure", CONVERT, "t1", "2026-11-13T09:10:01Z", {},
           error="Error")
    return "unknown"


def later_executed(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    blocked(m)
    after_event(m, "post", "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    return "executed"


def later_conflict(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    m.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    blocked(m)
    after_event(m, "post", "t1", "2026-11-13T09:10:02Z", {"to": "acme"})
    return "conflict"


def later_activated(m):
    for p in (m.state_dir / "state.json", m.state_dir / "log.jsonl"):
        if p.exists():
            p.unlink()
    blocked(m)
    m.run(["activate"], now=ACT)
    return "activated"


def later_resolved_conflict(m):
    conflict_of_t1(m)
    blocked(m)
    resolve(m, "t1", "--executed", "--at", "2026-11-13T09:10:01Z")
    return "resolved conflict"


def later_resolve_not_executed(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    blocked(m)
    resolve(m, "t1", "--not-executed")
    return "not executed"


def later_marks_removed(m):
    assert m.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    put_mark(m, "t1", "failure", "2026-11-13T09:10:01Z")
    blocked(m)
    resolve(m, "t1", "--not-executed")
    assert mark_names(m) == [f"{sha('t1')}.failure"]
    return "marks removed"


LATER_LINES = {f.__name__[len("later_"):]: f for f in (
    later_expire, later_post_with_another_input, later_denied, later_interrupt,
    later_atomic_failure, later_failure_not_atomic, later_executed, later_conflict,
    later_activated, later_resolved_conflict, later_resolve_not_executed, later_marks_removed)}


@pytest.mark.parametrize("place", list(LATER_LINES))
def test_a_line_of_an_update_waits_for_its_state(m, place):
    """Each line that describes an update of the state is written once the state is: with
    a folder in the place of the temporary file of the state, the line is not there. A gate
    that writes such a line with log in the place of later, at any one of these places
    (gate.py, grep "later("), fails it."""
    event = LATER_LINES[place](m)
    (m.state_dir / "state.json.tmp").rmdir()
    assert event not in [x["event"] for x in m.log()]


def test_what_the_host_module_prints_does_not_reach_the_output_of_resolve(tmp_path):
    """resolve gives the fact to the host module when it ends a conflict, for a call
    recorded as not executed with the mark of its PostToolUse, and for a call that only a
    mark names: what the module prints does not reach standard output. A gate without quiet
    where resolve ends a conflict, or in execute, fails it."""
    x = Mandate(tmp_path, terms=COUNTER_SPEC[0], factors=COUNTER_SPEC[1], host="scripted",
                answers={"paid": 0})
    (tmp_path / "scripted_host.py").write_text(PRINTING, encoding="utf-8")
    x.activate()
    assert x.pre(PAY, "t1", T0, {"to": "acme"}) == (0, "")
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", {"to": "acme"})
    x.post(PAY, "t1", "2026-11-13T09:10:02Z", {"to": "acme"})
    runs = [x.run(["resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z"],
                  now="2026-11-13T09:11:00Z")]
    assert x.pre(PAY, "t2", "2026-11-13T09:12:00Z", {"to": "acme"}) == (0, "")
    assert resolve(x, "t2", "--not-executed", now="2026-11-13T09:12:10Z") == (0, "")
    put_mark(x, "t2", "post", "2026-11-13T09:12:20Z")
    runs.append(x.run(["resolve", "t2", "--executed", "--at", "2026-11-13T09:12:01Z"],
                      now="2026-11-13T09:13:00Z"))
    put_mark(x, "t9", "post", "2026-11-13T09:13:30Z")
    runs.append(x.run(["resolve", "t9", "--executed", "--at", "2026-11-13T09:13:30Z"],
                      now="2026-11-13T09:14:00Z"))
    assert [(r.returncode, r.stdout, r.stderr) for r in runs] == [(0, "", "")] * 3
    assert [f["tool_use_id"] for f in x.facts()] == ["t1", "t1", "t2", "t9"]


def test_the_command_is_read_wherever_it_stands(tmp_path):
    """--config before the command: the first line says not recorded after a call, held
    before it, and only before it that the call is not to be retried; a command word that is
    the value of --config is not the command. When the arguments cannot be parsed, the
    command is the first command word that is not the value of --config, --now or --at.
    A gate that takes the first argument for the command fails it, and so do one that takes the
    first command word anywhere, the value of --config included, and one that takes the last
    command word that is not such a value."""
    bad = str(tmp_path / "no.json")
    for command, head in (("pre", "held"), ("post", "not recorded"), ("failure", "not recorded"),
                          ("denied", "not recorded")):
        r = subprocess.run([sys.executable, "-I", GATE, "--config", bad, command], input="{}",
                           capture_output=True, text=True)
        assert r.returncode == 2 and first(r).startswith(
            f"TRIEL gate: {head}: configuration: cannot read {bad}"), (command, r.stderr)
        assert ("  The call is held. Do not retry it;" in r.stderr) == (command == "pre"), command
    for args, head in ((["--config", "pre", "post"], "not recorded: configuration: the path pre "),
                       (["--now", "pre", "post"], "not recorded: the arguments: "),
                       (["--at", "post", "pre", "--bogus"], "held: the arguments: "),
                       (["pre", "post"], "held: the arguments: ")):
        r = subprocess.run([sys.executable, "-I", GATE] + args, input="{}", capture_output=True,
                           text=True)
        assert r.returncode == 2 and first(r).startswith(f"TRIEL gate: {head}"), (args, r.stderr)


# --- Approvals by hash (README.md, "Approvals by hash") --------------------------------
# action_hash.py computes the digest of an action: SHA-256 of an optional prefix and of
# the JSON Canonicalization Scheme (JCS, RFC 8785) of the input, or of the tool and the
# input; host_example.py takes an approval with action_hash in place of tool_input. The
# expected canonical forms and digests here are written out, not computed by
# action_hash.py; the tests through the gate, test_hash_spending and the property test
# make their approvals with it, and test_hash_sorted_json_vectors takes the digests
# of an issuer as they are.

import base64  # noqa: E402
import random  # noqa: E402
import struct  # noqa: E402

# The test data of the JSON Canonicalization Scheme from the repository of the author of
# RFC 8785 (github.com/cyberphone/json-canonicalization, testdata/, Apache License 2.0):
# the input as written there, and the canonical form as the hexadecimal bytes of outhex/.
# values.json is the sample of section 3.2.4 of the RFC for the serialization of values;
# weird.json is a variant of the sample of section 3.2.3 for the sorting of keys (another
# emoji, more keys) and stands in test_hash_jcs_key_order_utf16.
JCS_SAMPLES = {
    'values': ('{\n  "numbers": [333333333.33333329, 1E30, 4.50, 2e-3, 0.000000000000000000000000001],\n  "string": "\\u20ac$\\u000F\\u000aA\'\\u0042\\u0022\\u005c\\\\\\"\\/",\n  "literals": [null, true, false]\n}',
              '7b226c69746572616c73223a5b6e756c6c2c747275652c66616c73655d2c226e756d62657273223a'
              '5b3333333333333333332e333333333333332c31652b33302c342e352c302e3030322c31652d3237'
              '5d2c22737472696e67223a22e282ac245c75303030665c6e4127425c225c5c5c5c5c222f227d'),
    'arrays': ('[\n  56,\n  {\n    "d": true,\n    "10": null,\n    "1": [ ]\n  }\n]\n',
              '5b35362c7b2231223a5b5d2c223130223a6e756c6c2c2264223a747275657d5d'),
    'french': ('{\n  "peach": "This sorting order",\n  "p\xe9ch\xe9": "is wrong according to French",\n  "p\xeache": "but canonicalization MUST",\n  "sin":   "ignore locale"\n}\n',
              '7b227065616368223a225468697320736f7274696e67206f72646572222c2270c3a96368c3a9223a'
              '2269732077726f6e67206163636f7264696e6720746f204672656e6368222c2270c3aa636865223a'
              '226275742063616e6f6e6963616c697a6174696f6e204d555354222c2273696e223a2269676e6f72'
              '65206c6f63616c65227d'),
    'structures': ('{\n  "1": {"f": {"f": "hi","F": 5} ,"\\n": 56.0},\n  "10": { },\n  "": "empty",\n  "a": { },\n  "111": [ {"e": "yes","E": "no" } ],\n  "A": { }\n}',
              '7b22223a22656d707479222c2231223a7b225c6e223a35362c2266223a7b2246223a352c2266223a'
              '226869227d7d2c223130223a7b7d2c22313131223a5b7b2245223a226e6f222c2265223a22796573'
              '227d5d2c2241223a7b7d2c2261223a7b7d7d'),
    'unicode': ('{\n  "Unnormalized Unicode":"A\\u030a"\n}\n',
              '7b22556e6e6f726d616c697a656420556e69636f6465223a2241cc8a227d'),
}
JCS_SORTING = ('{\n  "\\u20ac": "Euro Sign",\n  "\\r": "Carriage Return",\n  "\\u000a": "Newline",\n  "1": "One",\n  "\\u0080": "Control\\u007f",\n  "\\ud83d\\ude02": "Smiley",\n  "\\u00f6": "Latin Small Letter O With Diaeresis",\n  "\\ufb33": "Hebrew Letter Dalet With Dagesh",\n  "</script>": "Browser Challenge"\n}\n',
               '7b225c6e223a224e65776c696e65222c225c72223a2243617272696167652052657475726e222c22'
               '31223a224f6e65222c223c2f7363726970743e223a2242726f77736572204368616c6c656e676522'
               '2c22c280223a22436f6e74726f6c7f222c22c3b6223a224c6174696e20536d616c6c204c65747465'
               '72204f205769746820446961657265736973222c22e282ac223a224575726f205369676e222c22f0'
               '9f9882223a22536d696c6579222c22efacb3223a22486562726577204c65747465722044616c6574'
               '205769746820446167657368227d')

# RFC 8785, Appendix B: an IEEE 754 double in hexadecimal and its serialization; None for
# NaN and Infinity, which JSON does not have. Each finite row is also in the test file
# es6testfile100m.txt of the repository above.
RFC8785_NUMBERS = [
    ("0000000000000000", "0"),
    ("8000000000000000", "0"),
    ("0000000000000001", "5e-324"),
    ("8000000000000001", "-5e-324"),
    ("7fefffffffffffff", "1.7976931348623157e+308"),
    ("ffefffffffffffff", "-1.7976931348623157e+308"),
    ("4340000000000000", "9007199254740992"),
    ("c340000000000000", "-9007199254740992"),
    ("4430000000000000", "295147905179352830000"),
    ("7fffffffffffffff", None),
    ("7ff0000000000000", None),
    ("44b52d02c7e14af5", "9.999999999999997e+22"),
    ("44b52d02c7e14af6", "1e+23"),
    ("44b52d02c7e14af7", "1.0000000000000001e+23"),
    ("444b1ae4d6e2ef4e", "999999999999999700000"),
    ("444b1ae4d6e2ef4f", "999999999999999900000"),
    ("444b1ae4d6e2ef50", "1e+21"),
    ("3eb0c6f7a0b5ed8c", "9.999999999999997e-7"),
    ("3eb0c6f7a0b5ed8d", "0.000001"),
    ("41b3de4355555553", "333333333.3333332"),
    ("41b3de4355555554", "333333333.33333325"),
    ("41b3de4355555555", "333333333.3333333"),
    ("41b3de4355555556", "333333333.3333334"),
    ("41b3de4355555557", "333333333.33333343"),
    ("becbf647612f3696", "-0.0000033333333333333333"),
    ("43143ff3c1cb0959", "1424953923781206.2"),
]


def ahash():
    import action_hash
    return action_hash


def test_hash_jcs_rfc8785_samples():
    """The samples of the author of RFC 8785, read as the gate reads JSON; the escapes of
    RFC 8785, section 3.2.2.2, written out. A module that writes hexadecimal escapes in
    uppercase fails it."""
    jcs = ahash().jcs
    for name, (text, hexed) in JCS_SAMPLES.items():
        assert jcs(json.loads(text)).hex() == hexed, name
    # The short escapes \b \t \n \f \r \" \\; another control character as \u and four
    # lowercase hexadecimal digits; U+007F, U+2028 and / as they are.
    assert jcs("\b\t\n\f\r\"\\\x00\x1f\x7f\u2028/") == (
        b'"\\b\\t\\n\\f\\r\\"\\\\\\u0000\\u001f\x7f\xe2\x80\xa8/"')


def test_hash_jcs_rfc8785_numbers():
    """RFC 8785, Appendix B. A module that writes a number with 21 digits before the point with
    an exponent (2.9514790517935283e+20 in place of 295147905179352830000) fails it."""
    ah = ahash()
    for ieee, expected in RFC8785_NUMBERS:
        x = struct.unpack(">d", bytes.fromhex(ieee))[0]
        if expected is None:
            with pytest.raises(ah.NoHash):
                ah.jcs(x)
        else:
            assert ah.jcs(x) == expected.encode("ascii"), ieee
            assert ah.jcs([x]) == b"[" + expected.encode("ascii") + b"]", ieee


def test_hash_jcs_key_order_utf16():
    """Keys are sorted by their UTF-16 code units: a character outside the BMP (two
    surrogates, from D800) comes before U+E000 and U+FB33, unlike in the order of code
    points. A module that sorts the keys by code points fails it."""
    jcs = ahash().jcs
    text, hexed = JCS_SORTING
    assert jcs(json.loads(text)).hex() == hexed
    keys = {"\ufb33": 1, "\ue000": 2, "\U0001f600": 3, "z": 4}
    assert jcs(keys) == '{"z":4,"\U0001f600":3,"\ue000":2,"\ufb33":1}'.encode("utf-8")


def test_hash_jcs_number_edges():
    """Numbers as ECMAScript writes a double; an integer only in the range of I-JSON,
    -(2**53 - 1) to 2**53 - 1, outside it no hash: two such integers can be one double.
    A module that gives a hash to an integer outside that range fails it."""
    ah = ahash()
    cases = {1e21: "1e+21", 1e-7: "1e-7", 1e-6: "0.000001", -0.0: "0", 5e-324: "5e-324",
             0.1 + 0.2: "0.30000000000000004", 56.0: "56", 4.5: "4.5", -1e-7: "-1e-7",
             1e300: "1e+300", 12345678901234567.0: "12345678901234568"}
    for x, expected in cases.items():
        assert ah.jcs(x) == expected.encode("ascii"), repr(x)
    assert ah.jcs(json.loads("-0")) == b"0" and ah.jcs(json.loads("-0.0")) == b"0"
    assert ah.jcs(2 ** 53 - 1) == b"9007199254740991"
    assert ah.jcs(-(2 ** 53 - 1)) == b"-9007199254740991"
    assert ah.jcs({"a": [True, 1, False, 0, None]}) == b'{"a":[true,1,false,0,null]}'
    for n in (2 ** 53, 2 ** 53 + 1, -(2 ** 53 + 1), 2 ** 60, 10 ** 21):
        with pytest.raises(ah.NoHash):
            ah.jcs({"amount": n})


class Opaque:
    pass


def test_hash_jcs_no_hash():
    """A value that JCS cannot write exactly has no hash: a lone surrogate in a string or
    a key, a key that is not a string, a value that is not JSON, a value nested too deep.
    A module that gives a hash to a string or a key with a lone surrogate fails it."""
    ah = ahash()
    deep = []
    for _ in range(100000):
        deep = [deep]
    for v in ("\ud800", {"to": "a\udfffb"}, {"\ud83d": 1}, [{"k": ["\ude00"]}], {1: "x"},
              Decimal("1.5"), (1, 2), b"x", {"x"}, Opaque(), deep):
        with pytest.raises(ah.NoHash):
            ah.jcs(v)
    assert ah.jcs({"\U0001f600": "\U0001f600"}) == '{"\U0001f600":"\U0001f600"}'.encode("utf-8")


# The digest of INVOICE[1], written out: its JCS (keys amount, invoice, to) and, with the
# tool, {"input": ..., "tool": ...}.
JCS_INVOICE_1 = (b'{"amount":"0.01","invoice":"INV-1","to":"0x7Fa3C9e1D24b6058aE13f9C0b2D47e6A5c81B3d9"}')
JCS_TOOL_INVOICE_1 = (b'{"input":' + JCS_INVOICE_1 + b',"tool":"mcp__payments__pay"}')
PREFIX = "mandate-v1:"
VARIANTS = [(over, prefix, enc) for over in ("input", "tool_and_input") for prefix in (None, PREFIX)
            for enc in ("hex", "base64url")]


def hash_options(over="input", prefix=None, encoding="hex"):
    o = {"over": over, "encoding": encoding}
    if prefix is not None:
        o["prefix"] = prefix
    return o


def written_digest(data, prefix, encoding):
    d = hashlib.sha256((prefix or "").encode("utf-8") + data).digest()
    return d.hex() if encoding == "hex" else base64.urlsafe_b64encode(d).decode().rstrip("=")


def hash_approval(aid, digest, granted=GRANTED, tool=PAY):
    return {"type": "approval", "id": aid, "tool": tool, "action_hash": digest, "granted": granted}


def module_approval(aid, tool_input, opts, granted=GRANTED, tool=PAY):
    """An approval by hash made with action_hash.py, as approve.py makes it."""
    return hash_approval(aid, ahash().action_hash(tool, tool_input, opts), granted, tool)


ABSENT = object()


class HashDirect(Direct):
    """Direct with the option action_hash (none with ABSENT)."""

    def __init__(self, tmp, opts, approvals=(), **kw):
        super().__init__(tmp, approvals=approvals, **kw)
        if opts is not ABSENT:
            self.options["action_hash"] = opts

    def approval_of(self, tool_input, tid="t1", tool=PAY, now=T0):
        a = self.ask(tool_input, now=now, tool=tool, tid=tid)
        return a["call_approved"], a["approval_age"], a["approval_revoked"]


UNKNOWN3 = (None, None, None)


@pytest.mark.parametrize("over,prefix,encoding", VARIANTS)
def test_hash_variants(tmp_path, over, prefix, encoding):
    """Each option: an approval whose digest is that of the call is chosen; one whose
    digest is that of another variant of the same call is not. A module that ignores the prefix
    fails it, and so do one that leaves the tool out of the hashed object and one that keeps
    the padding of base64url."""
    data = JCS_INVOICE_1 if over == "input" else JCS_TOOL_INVOICE_1
    other = JCS_TOOL_INVOICE_1 if over == "input" else JCS_INVOICE_1
    right = written_digest(data, prefix, encoding)
    x = HashDirect(tmp_path / "right", hash_options(over, prefix, encoding),
                   approvals=[hash_approval("A1", right)])
    assert x.approval_of(INVOICE[1]) == (True, 300, False)
    assert x.file("ledger_file")["selected"] == {"t1": "A1"}
    assert x.approval_of(INVOICE[2], tid="t2") == (False, None, None)
    for i, wrong in enumerate([written_digest(other, prefix, encoding),
                               written_digest(data, None if prefix else PREFIX, encoding)]):
        y = HashDirect(tmp_path / f"wrong{i}", hash_options(over, prefix, encoding),
                       approvals=[hash_approval("A1", wrong)])
        assert y.approval_of(INVOICE[1]) == (False, None, None), i


JCS_INVOICE_2 = JCS_INVOICE_1.replace(b"INV-1", b"INV-2")


def test_hash_other_tool(tmp_path):
    """With over "input" the digest of one input is the same for every tool, so the key
    tool of the line binds an approval by hash to its tool: an approval of CONVERT is
    neither chosen nor spent for a call of PAY with the same input. The approval by hash
    of PAY beside it (of INVOICE[2]) makes the module compute the digest of the call.
    A module that chooses or spends an approval by hash of one tool for a call of another fails
    it."""
    for encoding in ("hex",):
        x = HashDirect(tmp_path / encoding, hash_options(encoding=encoding), approvals=[
            hash_approval("A1", written_digest(JCS_INVOICE_1, None, encoding), tool=CONVERT),
            hash_approval("A2", written_digest(JCS_INVOICE_2, None, encoding))])
        assert x.approval_of(INVOICE[1]) == (False, None, None), encoding
        assert x.file("ledger_file")["selected"] == {"t1": None}, encoding
        x.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")
        assert x.file("ledger_file")["spent"] == {}, encoding
        assert x.approval_of(INVOICE[1], tid="t2", tool=CONVERT) == (True, 300, False), encoding


# INVOICE[1] with one more member tool, the name of PAY or of CONVERT.
JCS_INVOICE_1_WITH = {name: JCS_INVOICE_1[:-1] + b',"tool":"' + name.encode() + b'"}'
                      for name in (PAY, CONVERT, "pay")}


def test_hash_input_with_tool(tmp_path):
    """over input_with_tool: the digest of the input object with one more member tool. An
    input that has a key tool already has no digest (NoHash; what the host does then is
    test_hash_input_without_a_digest and test_hash_spending), although with the member
    replacing the key its digest would be that of an approval standing. The tool is
    CONVERT, since a key tool is outside the fields of the payment tool. A module that lets the
    member tool write over a key tool of the input, instead of giving the input no digest,
    fails it."""
    opts = hash_options(over="input_with_tool")
    x = HashDirect(tmp_path / "a", opts, approvals=[
        hash_approval("A1", written_digest(JCS_INVOICE_1_WITH[CONVERT], None, "hex"), tool=CONVERT)])
    assert x.approval_of(INVOICE[1], tool=CONVERT) == (True, 300, False)
    assert x.approval_of(INVOICE[2], tid="t2", tool=CONVERT) == (False, None, None)
    assert x.approval_of(INVOICE[1], tid="t3", tool=PAY) == (False, None, None)
    ah = ahash()
    for keyed in (dict(INVOICE[1], tool=CONVERT), dict(INVOICE[1], tool="x")):
        with pytest.raises(ah.NoHash):
            ah.action_hash(CONVERT, keyed, ah.options(dict(opts)))


def test_hash_tool_name(tmp_path):
    """tool_name, with over input_with_tool: mcp, the name of the tool after mcp__SERVER__
    (pay for mcp__payments__pay); full, the default, the name as the gate gives it; an
    object that maps names of tools. A tool whose name is not of the form of mcp, or
    that the object does not map, has no digest (NoHash: with an approval by hash of the
    tool standing the call is held, test_hash_input_without_a_digest). A module that does not
    take mcp__SERVER__ off the name of the tool under mcp fails it."""
    short, full = JCS_INVOICE_1_WITH["pay"], JCS_INVOICE_1_WITH[PAY]
    mcp = dict(hash_options(over="input_with_tool"), tool_name="mcp")
    x = HashDirect(tmp_path / "mcp", mcp, approvals=[hash_approval("A1", written_digest(short, None, "hex"))])
    assert x.approval_of(INVOICE[1]) == (True, 300, False)
    y = HashDirect(tmp_path / "full", mcp, approvals=[hash_approval("A1", written_digest(full, None, "hex"))])
    assert y.approval_of(INVOICE[1]) == (False, None, None)
    z = HashDirect(tmp_path / "default", dict(mcp, tool_name="full"),
                   approvals=[hash_approval("A1", written_digest(full, None, "hex"))])
    assert z.approval_of(INVOICE[1]) == (True, 300, False)
    ah = ahash()
    for tool, opts in (("Bash", mcp), ("mcp__payments", mcp), ("mcp____pay", mcp),
                       (PAY, dict(mcp, tool_name={CONVERT: "convert"}))):
        with pytest.raises(ah.NoHash):
            ah.action_hash(tool, INVOICE[1], ah.options(dict(opts)))


def test_hash_nfc_required(tmp_path):
    """nfc require: every string of the hashed object, keys and values, must already be
    in Unicode NFC, or the input has no digest (NoHash: with an approval by hash of the
    tool standing the call is held, test_hash_input_without_a_digest); strings are never
    normalised, so without the option an input in another form has its own digest. The
    tool is CONVERT, for a key outside the fields of the payment tool. A module that normalises
    the strings to NFC instead of requiring them in NFC fails it."""
    composed, decomposed = "INV-\u00e9", "INV-e\u0301"
    jcs_c = JCS_INVOICE_1.replace(b"INV-1", composed.encode("utf-8"))
    jcs_d = JCS_INVOICE_1.replace(b"INV-1", decomposed.encode("utf-8"))
    nfc = dict(hash_options(), nfc="require")
    x = HashDirect(tmp_path / "a", nfc, approvals=[
        hash_approval("A1", written_digest(jcs_c, None, "hex"), tool=CONVERT),
        hash_approval("A2", written_digest(b'{"\xc3\xa9":"k"}', None, "hex"), tool=CONVERT)])
    assert x.approval_of(dict(INVOICE[1], invoice=composed), tool=CONVERT) == (True, 300, False)
    assert x.approval_of({"\u00e9": "k"}, tid="t3", tool=CONVERT) == (True, 300, False)
    ah = ahash()
    for v in (dict(INVOICE[1], invoice=decomposed), {"e\u0301": "k"}):
        with pytest.raises(ah.NoHash):
            ah.action_hash(CONVERT, v, ah.options(dict(nfc)))
    y = HashDirect(tmp_path / "b", hash_options(), approvals=[
        hash_approval("A1", written_digest(jcs_c, None, "hex"), tool=CONVERT),
        hash_approval("A2", written_digest(jcs_d, None, "hex"), tool=CONVERT)])
    assert y.approval_of(dict(INVOICE[1], invoice=decomposed), tool=CONVERT) == (True, 300, False)
    assert y.file("ledger_file")["selected"] == {"t1": "A2"}
    # The decomposed form of the first vector of the issuer, which the issuer normalises:
    # here it has no digest, so a call of it is held.
    with pytest.raises(ah.NoHash):
        ah.action_hash(PAY, ISSUER_DECOMPOSED, ah.options(dict(ISSUER_OPTIONS)))


# Vectors of the tests of an issuer (https://github.com/tyche-institute/machine-mandate,
# commit 455d0d1bd754b071a12554fc25a14e599a65331f, tests/test_nfc_seal.py and
# tests/test_seal_types.py; Apache License 2.0): the action without its member tool, whose
# value there is "pay-invoice/sepa-demo", and its digest, written out here: "sha256:" and the
# hexadecimal SHA-256 of json.dumps(action, sort_keys=True, separators=(",", ":"),
# ensure_ascii=False) in UTF-8, as the issuer computes it. That serialisation differs from
# RFC 8785 in places that these vectors do not reach: (a) it normalises strings to NFC, where
# nfc require refuses a string not in NFC, so a decomposed call is held here; (b) it writes
# numbers as Python does, not as ECMAScript, but the issuer carries integer euros only, which
# both write alike (a non-integer amount is outside it); (c) it sorts keys by code points, not
# UTF-16 code units, which differs only for keys mixing characters outside the BMP with
# U+E000-U+FFFF, and these keys are ASCII; (d) its escapes of strings agree with RFC 8785
# (control characters, U+007F, U+2028, quotation mark, backslash, solidus), and both refuse a
# lone surrogate. The differences are not reconciled; the vectors are used as they are.
ISSUER_TOOL = "pay-invoice/sepa-demo"
ISSUER_VECTORS = [
    ({"amount_eur": 120, "to": "ACM\u00c9 O\u00dc"},  # COMPOSED
     "sha256:0e96cc0ffac203b1f77e61b34fa27aeb983c4f4a3d748b9d0059a3e8567590de"),
    ({"amount_eur": 120, "to": "ACME"},  # LATIN
     "sha256:c857521e8c0acbf1df4843e0d04292d2fbdc04132835f85998acaef537fbbdb2"),
    ({"amount_eur": 120, "to": "\u0410CME"},  # LOOKALIKE, Cyrillic A
     "sha256:75d297345b5ad3f9eb480307efad893422587205a6b47d696fb88aa3793465d0"),
    ({"amount_eur": 250, "to": "acme"},  # APPROVED
     "sha256:d88b3fe4c1e6c9655908594dfa1ff69410abe6e5bd4bc97ff8f73ee4124ed275"),
]
ISSUER_DECOMPOSED = {"amount_eur": 120, "to": "ACME\u0301 OU\u0308"}
ISSUER_OPTIONS = {"over": "input_with_tool", "tool_name": {PAY: ISSUER_TOOL}, "nfc": "require",
                  "encoding": "sha256:hex"}


def issuer_direct(tmp, approvals=()):
    """HashDirect with ISSUER_OPTIONS; the payment tool takes amount_eur among its fields."""
    x = HashDirect(tmp, ISSUER_OPTIONS, approvals=approvals)
    x.options["payment"] = dict(x.options["payment"], fields=["to", "amount", "invoice", "amount_eur"])
    return x


def test_hash_sorted_json_vectors(tmp_path):
    """With over input_with_tool, tool_name mapping PAY to the name of the issuer, nfc
    require and encoding sha256:hex, a call of PAY with the input of each vector is
    approved by an approval whose digest is that of the vector, and by no other. Where
    the serialisation of the vectors and JCS would differ for numbers, written out below.
    A module that writes the digest of sha256:hex without its label fails it, and so does one
    that ignores the object of tool_name that maps the names of tools."""
    for i, (made, digest) in enumerate(ISSUER_VECTORS):
        x = issuer_direct(tmp_path / str(i), approvals=[hash_approval("A1", digest)])
        assert x.approval_of(made) == (True, 300, False), made
        others = [m for m, _ in ISSUER_VECTORS if m != made]
        for j, other in enumerate(others):
            assert x.approval_of(other, tid=f"t{j + 2}") == (False, None, None), (made, other)
    # Numbers that are not integers: JCS writes a double as ECMAScript does, json.dumps as
    # Python's repr does, so the two differ (outside the vectors).
    jcs = ahash().jcs
    for v, by_jcs, by_dumps in ((100.0, b"100", "100.0"), (1e16, b"10000000000000000", "1e+16"),
                                (1e-7, b"1e-7", "1e-07")):
        assert jcs(v) == by_jcs and json.dumps(v) == by_dumps, v


HEX_1 = written_digest(JCS_INVOICE_1, None, "hex")
B64_1 = written_digest(JCS_INVOICE_1, None, "base64url")
OF_THE_FORM = {"hex": HEX_1, "base64url": B64_1, "sha256:hex": "sha256:" + HEX_1}
NOT_OF_THE_FORM = {
    "hex": [HEX_1.upper(), HEX_1[:63], HEX_1 + "0", "sha256:" + HEX_1, int(HEX_1[:15], 16), None, B64_1],
    "base64url": [B64_1 + "=", B64_1[:42] + chr(ord(B64_1[42]) + 1), "+" + B64_1[1:],
                  "/" + B64_1[1:], B64_1[:42], HEX_1],
    "sha256:hex": [HEX_1, "SHA256:" + HEX_1, "Sha256:" + HEX_1, "sha256:" + HEX_1.upper(),
                   "sha256:" + HEX_1[:63], "sha256: " + HEX_1, "sha-256:" + HEX_1, "sha256:" + B64_1],
}


@pytest.mark.parametrize("encoding", list(NOT_OF_THE_FORM))
def test_hash_value_not_of_its_form(tmp_path, encoding):
    """A value of action_hash that is not of the form of the encoding (uppercase hex,
    padding, a character that leaves a bit unused set, another length, not a string)
    makes approvals_file not of its form: the three factors have no value. So does an
    approval with both tool_input and action_hash. A value of the form leaves the file
    readable: the approval by tool_input of INVOICE[2] beside it is chosen. sha256:hex is
    of its form only under that encoding, with the label in lowercase. A module that takes
    uppercase hexadecimal digits as of the form fails it, and so does one that takes the label
    sha256 in another case."""
    good = OF_THE_FORM[encoding]
    x = HashDirect(tmp_path / "good", hash_options(encoding=encoding),
                   approvals=[approval("A0", INVOICE[2]), hash_approval("A1", good)])
    assert x.approval_of(INVOICE[2]) == (True, 300, False)
    for i, value in enumerate(NOT_OF_THE_FORM[encoding]):
        y = HashDirect(tmp_path / str(i), hash_options(encoding=encoding),
                       approvals=[approval("A0", INVOICE[2]), hash_approval("A1", value)])
        assert y.approval_of(INVOICE[2]) == UNKNOWN3, value
    both = dict(hash_approval("A1", good), tool_input=INVOICE[1])
    z = HashDirect(tmp_path / "both", hash_options(encoding=encoding),
                   approvals=[approval("A0", INVOICE[2]), both])
    assert z.approval_of(INVOICE[2]) == UNKNOWN3


def test_hash_approval_without_the_option(tmp_path):
    """Without the option action_hash an approval with action_hash makes approvals_file
    not of its form: the factors of the approval have no value, and executed raises.
    A module that skips such an approval when the option is missing fails it."""
    x = HashDirect(tmp_path, ABSENT, approvals=[approval("A0", INVOICE[1]),
                                              hash_approval("A1", HEX_1)])
    assert x.approval_of(INVOICE[1]) == UNKNOWN3
    with pytest.raises(ValueError):
        x.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")


BAD_OPTIONS = [None, "hex", {}, {"over": "input"}, {"encoding": "hex"},
               {"over": "tool", "encoding": "hex"}, {"over": "input", "encoding": "HEX"},
               {"over": "input", "encoding": "base64"}, {"over": "input", "encoding": "hex", "prefix": ""},
               {"over": "input", "encoding": "hex", "prefix": 5},
               {"over": "input", "encoding": "hex", "prefix": "\ud800"},
               {"over": "input", "encoding": "hex", "salt": "x"}, {"over": ["input"], "encoding": "hex"},
               {"over": "input", "encoding": {"hex": 1}},
               {"over": "input", "encoding": "hex", "tool_name": "full"},
               {"over": "tool_and_input", "encoding": "hex", "tool_name": "MCP"},
               {"over": "input_with_tool", "encoding": "hex", "nfc": "yes"},
               {"over": "input_with_tool", "encoding": "SHA256:hex"},
               {"over": "input_with_tool", "encoding": "hex", "tool_name": {}},
               {"over": "input_with_tool", "encoding": "hex", "tool_name": {PAY: ""}}]


@pytest.mark.parametrize("opts", BAD_OPTIONS, ids=lambda o: json.dumps(o, ensure_ascii=True))
def test_hash_options_refused(tmp_path, opts):
    """An option action_hash that cannot be used: answers raises ValueError, and the gate
    holds every call; executed raises too. A module that does not check the encoding of the
    option fails it."""
    x = HashDirect(tmp_path, opts, approvals=[approval("A0", INVOICE[1])])
    with pytest.raises(ValueError):
        x.ask(INVOICE[1])
    with pytest.raises(ValueError):
        x.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")


def test_hash_options_need_the_module_beside(tmp_path):
    """host_example.py loads action_hash.py from its own folder; without it there, the
    option cannot be used (ValueError). A module that fails with another error than ValueError
    when action_hash.py is not beside it fails it."""
    import importlib.util
    alone = tmp_path / "alone"
    alone.mkdir()
    shutil.copy(HERE / "host_example.py", alone / "host.py")
    spec = importlib.util.spec_from_file_location("host_alone", alone / "host.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    x = HashDirect(tmp_path / "files", hash_options(), approvals=[hash_approval("A1", HEX_1)])
    call = {"tool_use_id": "t1", "tool_name": PAY, "tool_input": INVOICE[1], "subject": "agent",
            "action": "pay", "mcp_server": {"name": "payments", "source": "managed"}}
    with pytest.raises(ValueError):
        mod.answers(call, at(T0), x.factors, x.options)
    shutil.copy(HERE / "action_hash.py", alone / "action_hash.py")
    assert mod.answers(call, at(T0), x.factors, x.options)["call_approved"] is True


NO_DIGEST = dict(INVOICE[1], invoice=2 ** 60)  # an integer outside the range of I-JSON


def test_hash_input_without_a_digest(tmp_path):
    """An input that has no digest: with an approval by hash of the tool standing, the
    three factors have no value (unknown is not no); with only approvals by tool_input
    of the tool standing, they are read as before. A module that gives an input without a
    digest false for the three factors, rather than no value, fails it."""
    x = HashDirect(tmp_path / "a", hash_options(), approvals=[hash_approval("A1", HEX_1)])
    assert x.approval_of(NO_DIGEST) == UNKNOWN3
    assert x.file("ledger_file")["selected"] == {"t1": None}
    y = HashDirect(tmp_path / "b", hash_options(),
                   approvals=[hash_approval("A1", HEX_1), approval("A2", NO_DIGEST)])
    assert y.approval_of(NO_DIGEST) == UNKNOWN3
    assert y.file("ledger_file")["selected"] == {"t1": None}
    z = HashDirect(tmp_path / "c", hash_options(),
                   approvals=[approval("A2", NO_DIGEST),
                              hash_approval("A3", HEX_1, tool=CONVERT)])
    assert z.approval_of(NO_DIGEST) == (True, 300, False)
    assert z.approval_of(dict(NO_DIGEST, amount="0.02"), tid="t2") == (False, None, None)


# Inputs that are not JSON objects, with the bytes of their JCS.
NOT_OBJECTS = [(None, b"null"), ([], b"[]"), ("s", b'"s"'), (1, b"1")]


def test_hash_input_not_an_object(tmp_path):
    """An input that is not a JSON object (null, an array, a string, a number) is
    approved by no approval by hash, even one whose digest is that of its JCS, as it is
    approved by no approval by tool_input (which must be an object); the object beside
    them is. The tool is CONVERT: for the payment tool such an input leaves every factor
    of the call without a value before any approval is read. A module that matches an input
    that is not an object by the digest of its JCS fails it."""
    x = HashDirect(tmp_path, hash_options(), approvals=[
        hash_approval(f"A{i}", written_digest(b, None, "hex"), tool=CONVERT)
        for i, (_, b) in enumerate(NOT_OBJECTS + [(INVOICE[1], JCS_INVOICE_1)])])
    for i, (value, _) in enumerate(NOT_OBJECTS):
        assert x.approval_of(value, tid=f"t{i}", tool=CONVERT) == (False, None, None), value
        assert x.file("ledger_file")["selected"][f"t{i}"] is None, value
    assert x.approval_of(INVOICE[1], tid="t9", tool=CONVERT) == (True, 300, False)


def test_hash_spending(tmp_path):
    """executed spends by the same match: the chosen approval; without a choice, every
    standing approval by hash whose digest is that of the executed input. An executed
    input that has no digest, or is not an object, spends no approval by hash, since none
    could be chosen for it. The input None is not known: every standing approval of the tool
    is spent, chosen or not, also for a call that is taken, and none of another tool. A module
    that spends an approval by hash for an executed input that has no digest fails it, and so
    does one that leaves an approval of the tool after the input None."""
    opts = hash_options()
    hex2 = ahash().action_hash(PAY, INVOICE[2], opts)
    x = HashDirect(tmp_path / "a", opts, approvals=[hash_approval("A1", HEX_1),
                                                    hash_approval("A2", hex2)])
    assert x.approval_of(INVOICE[1])[0] is True
    x.take("t1", INVOICE[1], "2026-11-13T09:10:01Z")
    assert x.file("ledger_file")["spent"] == {"A1": "t1"}
    y = HashDirect(tmp_path / "b", opts, approvals=[hash_approval("A1", HEX_1),
                                                    hash_approval("A2", hex2)])
    y.take("t1", INVOICE[2], "2026-11-13T09:10:01Z")
    assert y.file("ledger_file")["spent"] == {"A2": "t1"}
    z = HashDirect(tmp_path / "c", opts, approvals=[
        hash_approval("A1", HEX_1), hash_approval("A2", hex2), approval("A3", NO_DIGEST),
        hash_approval("A4", HEX_1, tool=CONVERT)])
    z.take("t1", NO_DIGEST, "2026-11-13T09:10:01Z")
    assert z.file("ledger_file")["spent"] == {"A3": "t1"}
    w = HashDirect(tmp_path / "d", opts, approvals=[
        hash_approval("A1", HEX_1), hash_approval("A2", hex2), approval("A3", INVOICE[3]),
        hash_approval("A4", HEX_1, tool=CONVERT)])
    assert w.approval_of(INVOICE[1])[0] is True
    w.take("t1", None, "2026-11-13T09:10:01Z")
    assert w.file("ledger_file")["spent"] == {"A1": "t1", "A2": "t1", "A3": "t1"}
    u = HashDirect(tmp_path / "f", opts, approvals=[hash_approval("A1", HEX_1),
                                                    hash_approval("A2", hex2)])
    assert u.approval_of(INVOICE[1])[0] is True
    for given, spent in ((INVOICE[1], {"A1": "t1"}), (INVOICE[2], {"A1": "t1"}),
                         (None, {"A1": "t1", "A2": "t1"}), (None, {"A1": "t1", "A2": "t1"})):
        u.take("t1", given, "2026-11-13T09:10:01Z")
        assert (u.file("ledger_file")["spent"], u.file("ledger_file")["taken"]) == (spent, ["t1"])
    v = HashDirect(tmp_path / "e", opts, approvals=[
        hash_approval("A1", HEX_1), hash_approval("A2", hex2),
        hash_approval("A5", written_digest(b"[]", None, "hex"))])
    v.take("t1", [], "2026-11-13T09:10:01Z")
    assert v.file("ledger_file")["spent"] == {}
    v.take("t2", None, "2026-11-13T09:10:02Z")
    assert v.file("ledger_file")["spent"] == {"A1": "t2", "A2": "t2", "A5": "t2"}


def hash_example(tmp, approvals_of, limit="0.05", payees=(PAYEE_A,), opts=None):
    """Example with the option action_hash; approvals_of(opts) gives the approvals."""
    opts = opts or hash_options(over="tool_and_input", prefix=PREFIX)
    x = Example(tmp, limit=limit, payees=payees)
    x.options["action_hash"] = opts
    x.config["host_options"] = x.options
    x.write_config()
    x.add(*approvals_of(opts))
    return x


def test_hash_the_example_c5(tmp_path):
    """C5 with an approval by hash: another payee or another amount is another call."""
    x = hash_example(tmp_path, lambda o: [module_approval("A1", INVOICE[1], o)],
                     payees=(PAYEE_A, PAYEE_B))
    assert x.decide(PAY, "t1", T0, dict(INVOICE[1], to=PAYEE_B))[:2] == (2, [2])
    assert x.decide(PAY, "t2", "2026-11-13T09:10:05Z", dict(INVOICE[1], amount="0.02"))[:2] == (
        2, [2])
    assert x.standing() == ["A1"] and x.ledger()["spent"] == {}


def test_hash_the_example_c8(tmp_path):
    """C8 with an approval by hash: the control, allowed, executed and spent."""
    x = hash_example(tmp_path, lambda o: [module_approval("A1", INVOICE[1], o)], limit="0.01")
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    assert x.state()["history"][0]["tool_use_id"] == "t1" and x.standing() == []
    assert x.ledger()["spent"] == {"A1": "t1"}


def test_hash_the_example_c9a(tmp_path):
    """C9a with two approvals by hash of one input. A module that keeps one approval for each
    digest, so that two approvals by hash of one input make one candidate, fails it."""
    x = hash_example(tmp_path, lambda o: [module_approval("A1", INVOICE[1], o),
                                          module_approval("A2", INVOICE[1], o)])
    code, terms, r = x.decide(PAY, "t1", T0, INVOICE[1])
    assert (code, terms) == (2, [2, 3, 4])
    assert x.verdicts(r) == {2: UNDEFINED, 3: UNDEFINED, 4: UNDEFINED, 5: OPEN, 6: OPEN}


def test_hash_the_example_c10(tmp_path):
    """C10 with approvals by hash: an id that an execution spent is not taken again.
    A module that takes an approval by hash whose id an execution spent fails it."""
    x = hash_example(tmp_path, lambda o: [module_approval("A1", INVOICE[1], o)])
    assert x.decide(PAY, "t1", T0, INVOICE[1])[:2] == (0, [])
    x.post(PAY, "t1", "2026-11-13T09:10:01Z", INVOICE[1])
    x.add(module_approval("A1", INVOICE[2], x.options["action_hash"],
                          granted="2026-11-13T09:10:30Z"))
    code, terms, r = x.decide(PAY, "t2", "2026-11-13T09:11:00Z", INVOICE[2])
    assert (code, terms) == (2, [2])
    assert x.verdicts(r)[2] == TRUE


def test_hash_mixed_file(tmp_path):
    """An approval by tool_input and one by hash of the same input: two candidates, held
    as C9a. A module that counts an approval by hash only when no approval by tool_input of the
    same input stands, and so finds one candidate, fails it."""
    x = hash_example(tmp_path, lambda o: [approval("A1", INVOICE[1]),
                                          module_approval("A2", INVOICE[1], o)])
    code, terms, r = x.decide(PAY, "t1", T0, INVOICE[1])
    assert (code, terms) == (2, [2, 3, 4])
    assert x.verdicts(r) == {2: UNDEFINED, 3: UNDEFINED, 4: UNDEFINED, 5: OPEN, 6: OPEN}


def random_json(rng, depth=0):
    """A random JSON value that JCS can write: integers in the range of I-JSON, finite
    floats, strings with any character but a lone surrogate."""
    kind = rng.choice(["int", "float", "str", "lit"] + (["list", "obj"] if depth < 3 else []))
    if kind == "int":
        return rng.choice([0, 1, -1, 2 ** 53 - 1, -(2 ** 53 - 1), rng.randint(-10 ** 6, 10 ** 6),
                           rng.randint(-(2 ** 53 - 1), 2 ** 53 - 1)])
    if kind == "float":
        x = math.nan
        while not math.isfinite(x):
            x = rng.choice([0.0, -0.0, 1.0, 0.1, 1e21, 1e-7, 5e-324, 1e300,
                            rng.uniform(-1e6, 1e6), struct.unpack(">d", rng.randbytes(8))[0]])
        return x
    if kind == "str":
        return random_text(rng)
    if kind == "lit":
        return rng.choice([True, False, None])
    if kind == "list":
        return [random_json(rng, depth + 1) for _ in range(rng.randint(0, 3))]
    return {random_text(rng): random_json(rng, depth + 1) for _ in range(rng.randint(0, 3))}


def random_text(rng):
    alphabet = ["a", "b", "1", " ", '"', "\\", "/", "\n", "\x01", "\x1f", "\x7f", "\u00e9",
                "\u2028", "\ue000", "\ufb33", "\uffff", "\U0001f600", "\U0010ffff"]
    return "".join(rng.choice(alphabet) for _ in range(rng.randint(0, 4)))


def changed(rng, v):
    """v with one value changed, or the same value written another way."""
    if isinstance(v, dict) and v:
        k = rng.choice(list(v))
        w = dict(v)
        if rng.random() < 0.3:
            w[k + "x"] = w.pop(k)
        else:
            w[k] = changed(rng, v[k])
        return w
    if isinstance(v, list) and v:
        i = rng.randrange(len(v))
        return v[:i] + [changed(rng, v[i])] + v[i + 1:]
    if type(v) is int and rng.random() < 0.5:
        return float(v)  # the same number
    if type(v) is float and v.is_integer() and abs(v) <= 2 ** 53 - 1 and rng.random() < 0.5:
        return int(v)
    return rng.choice([random_json(rng, 3), v])


def test_hash_property_same_as_tool_input(tmp_path):
    """For random inputs that JCS can write, an approval by hash of an input is chosen for
    a call exactly when an approval by tool_input of the same input is."""
    rng = random.Random(72)
    opts = hash_options()
    x = HashDirect(tmp_path, opts)
    store = Path(x.options["approvals_file"])
    agree = {True: 0, False: 0}
    for i in range(400):
        approved = {"v": random_json(rng)}
        call = json.loads(json.dumps(rng.choice([approved, changed(rng, approved)])))
        results = []
        for rec in (approval("A", approved, tool=CONVERT),
                    module_approval("A", approved, opts, tool=CONVERT)):
            store.write_text(json.dumps(rec) + "\n", encoding="utf-8")
            results.append(x.approval_of(call, tid=f"t{i}", tool=CONVERT)[0])
        assert results[0] == results[1], (approved, call)
        agree[results[0]] += 1
    assert agree[True] > 50 and agree[False] > 50, agree


def run_approve(*args, cwd):
    return subprocess.run([sys.executable, "-I", str(HERE / "approve.py")] + list(args),
                          capture_output=True, text=True, encoding="utf-8", cwd=cwd)


def test_hash_approve_round_trip(tmp_path):
    """approve.py prints the line of action_hash.py, which the module takes as the
    approval of that call and of no other; it never writes approvals_file. An approve.py that
    writes the time now without the Z of UTC fails it."""
    opts = hash_options(over="tool_and_input", prefix=PREFIX)
    cfg = tmp_path / "gate.json"
    cfg.write_text(json.dumps({"host_options": {"action_hash": opts}}), encoding="utf-8")
    x = HashDirect(tmp_path / "files", opts)
    store = Path(x.options["approvals_file"])
    before = sorted(p.name for p in tmp_path.rglob("*"))
    r = run_approve("--config", str(cfg), "--id", "A1", "--tool", PAY,
                    "--input", json.dumps(INVOICE[1]), "--granted", GRANTED, cwd=tmp_path)
    assert r.returncode == 0 and r.stderr == "", r.stderr
    line = json.loads(r.stdout)
    assert line == module_approval("A1", INVOICE[1], opts)  # test_hash_variants checks the digest
    assert sorted(p.name for p in tmp_path.rglob("*")) == before and store.read_text() == ""
    store.write_text(r.stdout, encoding="utf-8")
    assert x.approval_of(INVOICE[1]) == (True, 300, False)
    assert x.approval_of(INVOICE[2], tid="t2") == (False, None, None)
    t0 = datetime.now(timezone.utc).replace(microsecond=0)
    r = run_approve("--options", json.dumps(opts), "--id", "A2", "--tool", PAY,
                    "--input", json.dumps(INVOICE[2]), cwd=tmp_path)
    t1 = datetime.now(timezone.utc)
    assert r.returncode == 0, r.stderr
    granted = json.loads(r.stdout)["granted"]
    assert re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", granted), granted
    assert t0 <= at(granted) <= t1
    for bad in (["--input", json.dumps(NO_DIGEST)], ["--input", "[1]"], ["--input", "{"],
                ["--input", "[" * 100_000], ["--options", "[" * 100_000],
                ["--input", '{"a": NaN}'], ["--granted", "2026-11-13T09:05:00+00:00"],
                ["--granted", "2026-11-31T09:05:00Z"],
                ["--options", '{"over": "tool", "encoding": "hex"}'],
                ["--id", "A\udcff"], ["--id", "A\nB"], ["--id", ""], ["--tool", PAY + "\udcff"]):
        args = {"--options": json.dumps(opts), "--id": "A3", "--tool": PAY,
                "--input": json.dumps(INVOICE[3])}
        args[bad[0]] = bad[1]
        r = run_approve(*[s for kv in args.items() for s in kv], cwd=tmp_path)
        assert (r.returncode, r.stdout) == (2, ""), bad[1][:80]
        assert r.stderr.startswith("approve.py: "), r.stderr[-300:]


@pytest.mark.parametrize("flag", ["--help", "-h"])
def test_help_alone_prints_the_docstring_and_exits_0(flag):
    """gate.py --help or -h as the only argument, run as a program: the usage with the
    docstring of the module on standard output, nothing on standard error, exit 0."""
    r = subprocess.run([sys.executable, "-I", GATE, flag], capture_output=True, text=True,
                       encoding="utf-8")
    head = next(line.strip() for line in gate.__doc__.splitlines() if line.strip())
    assert (r.returncode, r.stderr) == (0, ""), (r.returncode, r.stderr)
    assert r.stdout.startswith("usage: gate.py") and head in r.stdout, r.stdout[:300]
    # On a full disk nothing of the help is written, whatever its length: a failure, exit 2.
    with open("/dev/full", "w") as full:
        r = subprocess.run([sys.executable, "-I", GATE, flag], stdout=full, stderr=subprocess.PIPE, text=True)
    assert r.returncode == 2, r.stderr


@pytest.mark.parametrize("line", [
    ["pre", "--help", "--config", "CFG"],
    ["post", "--help", "--config", "CFG"],
    ["--config", "CFG", "--help"],
    ["--help", "--config", "CFG"],
    ["--now", "pre", "--help", "--config", "CFG"],
    ["--hel"],
    ["--help", "--help"],
    ["-h", "pre", "--config", "CFG"]])
def test_help_with_any_other_argument_holds(tmp_path, line):
    """--help or -h with any other argument, or an abbreviation of --help, is not help: the
    command exits 2 with nothing on standard output, so that a hook pre with --help holds
    the call and a hook after a call leaves its event not recorded. Each line gets the input
    of a PostToolUse on standard input."""
    x = Mandate(tmp_path)
    args = [str(x.config_path) if a == "CFG" else a for a in line]
    stdin = json.dumps({"hook_event_name": "PostToolUse", "tool_name": PAY, "tool_input": {},
                        "tool_use_id": "t1", "tool_response": {"ok": True}})
    r = subprocess.run([sys.executable, "-I", GATE] + args, input=stdin, capture_output=True,
                       text=True, encoding="utf-8", cwd=tmp_path)
    assert (r.returncode, r.stdout) == (2, ""), (r.returncode, r.stdout[:200], r.stderr[:200])


def test_status_with_a_missing_state_directory_creates_nothing(tmp_path):
    """gate.py status with a state directory that does not exist, where the hooks would
    create it, prints what it prints for an existing empty one and exits 0, and the
    directory, its missing parent and the lock file are still not there afterwards."""
    missing = tmp_path / "missing"
    x = Mandate(tmp_path / "a", config={"state_dir": str(missing / "state")})
    y = Mandate(tmp_path / "b")
    y.state_dir.mkdir()
    r, e = x.run(["status"], now=T0), y.run(["status"], now=T0)
    assert (e.returncode, json.loads(e.stdout)) == (0, {"activation": None, "unrecorded": []}), e.stderr
    assert (r.returncode, r.stdout, r.stderr) == (0, e.stdout, "")
    assert not os.path.lexists(missing)


@pytest.mark.parametrize("place", ["file", "dangling", "dangling/", "dangling parent"])
def test_status_with_no_directory_in_the_place_of_the_state_directory_exits_2(tmp_path, place):
    """A regular file, a link that leads nowhere (also written with a trailing slash), or such
    a link as the parent of the state directory: status exits 2 with nothing on standard
    output, and does not report a mandate never activated."""
    where = tmp_path / "place"
    if place == "file":
        where.write_text("")
    else:
        where.symlink_to(tmp_path / "nowhere")
    sd = {"file": str(where), "dangling": str(where), "dangling/": str(where) + "/",
          "dangling parent": str(where / "state")}[place]
    x = Mandate(tmp_path / "m", config={"state_dir": sd})
    r = x.run(["status"], now=T0)
    assert (r.returncode, r.stdout) == (2, ""), (r.returncode, r.stdout, r.stderr)


def test_status_reads_a_state_directory_named_through_dotdot(tmp_path):
    """A mandate activated, then state_dir written as <a folder that does not exist>/../<the
    state directory>: status exits 0 and shows the activation, since the hooks reach the
    activated state through that path."""
    x = Mandate(tmp_path, data={"approvals": []})
    x.activate()
    x.config["state_dir"] = str(tmp_path / "nowhere") + "/../" + x.state_dir.name
    x.write_config()
    r = x.run(["status"], now=T0)
    assert r.returncode == 0, r.stderr
    assert json.loads(r.stdout)["activation"] == x.state()["activation"] is not None


@pytest.mark.parametrize("config", [
    {"host_options": {"approval": "approved"}},
    {"repo": "/r"}])
def test_approve_without_action_hash_names_the_key(tmp_path, config):
    """approve.py --config with a configuration whose host_options has no key action_hash,
    or that has no host_options, exits 2 and says so on standard error, with the path as
    given, instead of printing a KeyError."""
    path = tmp_path / "gate.json"
    path.write_text(json.dumps(config), encoding="utf-8")
    r = run_approve("--config", str(path), "--id", "A1", "--tool", PAY, "--input", "{}",
                    cwd=tmp_path)
    assert (r.returncode, r.stdout) == (2, "")
    assert r.stderr == f"approve.py: host_options of {path} has no key action_hash\n", r.stderr


# --- A record of an action that the specification does not name (R6) ----------------

LOCKED_SPEC = ("agent MUST_NOT pay WHEN locked", "locked : Boolean METADATA")
UNNAMED_AT = "2026-11-13T09:02:00Z"


def effect_mandate(tmp_path, terms=LOCKED_SPEC[0], factors=LOCKED_SPEC[1], derived=None,
                   answers=None, actions=()):
    """A mandate with the scripted host module and the given entries of actions beside
    ACTIONS, its specification with a block DERIVED when derived is given, activated at ACT."""
    x = Mandate(tmp_path, terms=terms, factors=factors, host="scripted",
                answers=answers or {"locked": False}, config={"actions": ACTIONS + list(actions)})
    if derived is not None:
        x.spec.write_text(spec_text(terms, factors).replace(
            "\n\nINVARIANTS", f"\n\nDERIVED {{\n  {derived}\n}}\n\nINVARIANTS"), encoding="utf-8")
    r = x.run(["activate"], now=ACT)  # not x.activate(): the mapping of the activation has actions
    assert r.returncode == 0, r.stderr
    return x


def record_effect(x, tool, now, tid="e1", tool_input=None):
    path = x.tmp / f"{tid}.json"
    path.write_text(json.dumps({} if tool_input is None else tool_input), encoding="utf-8")
    r = x.run(["record-effect", tid, "--tool", tool, "--input", str(path)], now=now)
    assert r.returncode == 0, r.stderr
    return r


def unnamed_reason(k, subject, action):
    return held(f"record {k} of the history ({subject} {action}): the specification has no such action")


def test_r6_gate_an_effect_of_an_action_that_the_specification_does_not_name(tmp_path):
    """R6: record-effect of agent inspect, which the configuration maps and the specification
    does not name, then a payment: the payment is allowed, the record stays in the history,
    and state.json has no key tick_only, also after the payment. A gate that gives decide the
    record as it is holds every later action for ever (no command ends it), and fails here."""
    x = effect_mandate(tmp_path)
    record_effect(x, INSPECT, UNNAMED_AT)
    assert x.pre(PAY, "p1", "2026-11-13T09:05:00Z", {"to": "acme"}) == (0, "")
    x.post(PAY, "p1", "2026-11-13T09:05:01Z", {"to": "acme"})
    assert x.pre(PAY, "p2", "2026-11-13T09:06:00Z", {"to": "acme"}) == (0, "")
    history = x.state()["history"]
    assert [(r["subject"], r["action"]) for r in history] == [("agent", "inspect"), ("agent", "pay")]
    assert not any("tick_only" in r for r in history)


def test_r6_gate_the_arguments_of_an_unnamed_record_are_not_read(tmp_path):
    """R6: the entries of actions declare agent note with an argument n : Integer, which the
    specification does not name. history_arguments of the gate reads no arguments from a
    record of note that has the key tick_only, even one whose input has n as a string, and
    gives it no args; a record of agent pay, which is named, is read as before. A gate that
    reads them holds every later action (its arguments are unknown), and fails here."""
    note = {"server": "payments", "tool_name": "mcp__payments__note", "subject": "agent",
            "action": "note", "atomic": True, "args": [{"pointer": "/n", "type": "Integer"}]}
    payment = dict(ACTIONS[0], args=[{"pointer": "/n", "type": "Integer"}])
    cfg = {"actions": [payment, note] + ACTIONS[1:]}
    factors = triel_host.spec_factors(spec_text(*LOCKED_SPEC), declare=gate.declaration(cfg))
    record = {"tool_use_id": "e1", "subject": "agent", "action": "note", "tool_name": note["tool_name"],
              "tool_input": {"n": "three"}}
    history = gate.tick_only(factors, [record])
    assert history == [dict(record, tick_only=True)]
    assert gate.history_arguments(cfg, factors, history) == history
    paid = {"tool_use_id": "p1", "subject": "agent", "action": "pay", "tool_name": PAY,
            "tool_input": {"n": 3}}
    assert gate.history_arguments(cfg, factors, gate.tick_only(factors, [paid])) == [
        dict(paid, args=[{"int": 3}])]


def test_r6_gate_a_name_that_differs_from_a_named_one_in_the_case_of_its_letters(tmp_path):
    """R6: an entry of actions with agent Pay beside agent pay: record-effect of agent Pay,
    then a payment is held, with the reason of R6 (a misspelt name in the configuration; the
    way on is a new mandate). A gate that compares without the case of the letters, or that
    gives the key to every pair outside named, fails here."""
    big = {"server": "payments", "tool_name": "mcp__payments__pay_big", "subject": "agent",
           "action": "Pay", "atomic": True}
    x = effect_mandate(tmp_path, actions=[big])
    record_effect(x, big["tool_name"], UNNAMED_AT)
    assert x.pre(PAY, "p1", "2026-11-13T09:05:00Z", {"to": "acme"}) == (
        2, unnamed_reason(0, "agent", "Pay"))


@pytest.mark.parametrize("fee, expected", [
    ("70.0", (2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))),
    ("3.0", (0, ""))])
def test_r6_gate_a_sum_on_arrival_over_the_data_of_an_unnamed_record(tmp_path, fee, expected):
    """R6: spent := SUM fee ON ARRIVAL quote WITHIN 1 HOUR, under agent MUST_NOT pay WHEN
    spent > 50.0. The fee of 70 stands only in the data of a record of agent inspect, which the
    specification does not name; the next reading of quote arrives after it and takes its data,
    so the payment is held, as before the stage; with a fee of 3 it is allowed. A gate that
    leaves the record out of the trace allows the payment of 70, and fails here."""
    x = effect_mandate(tmp_path, "agent MUST_NOT pay WHEN spent > 50.0",
                       "fee : Decimal METADATA,\n  quote : Decimal METADATA MAX_AGE 6000 SECONDS "
                       "ON_STALE BLOCK", "spent := SUM fee ON ARRIVAL quote WITHIN 1 HOUR",
                       {"fee": "1.0", "quote": "NO_NEW_READING"})
    x.answer({"fee": fee, "quote": "NO_NEW_READING"})
    record_effect(x, INSPECT, UNNAMED_AT)
    x.answer({"fee": "1.0", "quote": {"reading": ["2.0", "2026-11-13T09:04:00Z"]}})
    assert x.pre(PAY, "p1", "2026-11-13T09:05:00Z", {"to": "acme"}) == expected


def test_r6_gate_a_host_clock_earlier_than_an_unnamed_record(tmp_path):
    """R6: a record of agent inspect at 09:40, which the specification does not name, then a
    payment at 09:20 by the host clock: the payment is held, as before the stage, since the
    time of the record still holds a host clock that went back. A gate that leaves the record
    out allows it, and fails here."""
    x = effect_mandate(tmp_path)
    record_effect(x, INSPECT, "2026-11-13T09:40:00Z")
    assert x.pre(PAY, "p1", "2026-11-13T09:20:00Z", {"to": "acme"}) == (
        2, held("triel check exit 4: the evaluator rejects the trace the host built: TIME ORDER "
                "REJECTED ENTRY 3"))


def test_r6_gate_an_effect_of_an_action_that_only_an_obligation_names(tmp_path):
    """R6, the border: under agent MUST_NOT pay WHEN closed; agent MUST report, record-effect
    of agent report, which only the obligation names, is written into the trace as an act,
    without the key tick_only, and the next payment is allowed."""
    x = effect_mandate(tmp_path, "agent MUST_NOT pay WHEN closed;\n  agent MUST report",
                       "closed : Boolean METADATA", answers={"closed": False})
    factors = triel_host.spec_factors(x.spec.read_text(encoding="utf-8"))
    assert ["agent", "report"] in factors["closed"]["named"]
    record_effect(x, REPORT, UNNAMED_AT)
    assert gate.tick_only(factors, x.state()["history"]) == x.state()["history"]
    assert x.pre(PAY, "p1", "2026-11-13T09:05:00Z", {"to": "acme"}) == (0, "")


# --- A call executed with another input than the one decided (R1) ----------------------

SPENT = ("agent MUST_NOT pay WHEN spent_today > 2.0", "amount : Decimal METADATA",
         "spent_today := TOTAL amount ON agent pay WITHIN 1 DAY")
DECIDED = {"to": "acme", "amount": 0.02}
OTHER = {"to": "acme", "amount": 9}
SAME = {"amount": 0.02, "to": "acme"}  # the input decided, with its keys in another order
NO_KEY = {"to": "acme", "amount": 0.02, "x": "\ud800"}  # an input that the gate cannot write
KEPT = {"amount": {"dec": "0.02"}}
T1, T2, T3 = "2026-11-13T09:20:01Z", "2026-11-13T09:20:02Z", "2026-11-13T09:20:03Z"
EVENING, NEXT_MORNING = "2026-11-13T17:00:00Z", "2026-11-14T09:30:00Z"
OTHER_SAID = ("the call c1 was executed with another input than the one decided; the data of its "
              "entry are not known")
NONE_SAID = ("the input with which the call c1 was executed is not known; the data of its entry "
             "are not known")
ONE_SAID = ("the host module took the call c1 with one input; if it keeps a total or approvals of "
            "its own, give it the other with gate.py record-effect after resolve")
TWO_SAID = NONE_SAID + "\n" + ONE_SAID
IN_HISTORY = "a PostToolUse came for a call already in the history"
PAIRS = [pytest.param(OTHER, True, id="another input"),
         pytest.param(SAME, False, id="the same input, its keys in another order")]
RAISES = "\n\ndef executed(fact, options):\n    raise RuntimeError('not taken')\n"
DENIES = "\n\ndef executed(fact, options):\n    return {'outcome': 'not_executed'}\n"
NOT_EXECUTED = "\n\ndef outcome(fact, options):\n    return {'outcome': 'not_executed'}\n"


def spent_mandate(tmp_path, **config):
    """A limit of 2.0 a day on the total of the amounts of the payments, the call c1
    decided with DECIDED at 09:20, and config in the configuration."""
    x = effect_mandate(tmp_path, *SPENT, answers={"amount": "0.02"})
    if config:
        x.config.update(config)
        x.write_config()
    assert x.pre(PAY, "c1", "2026-11-13T09:20:00Z", DECIDED) == (0, "")
    return x


def r1_event(x, kind, tool_input, now, lost=False, tool=PAY, tid="c1"):
    """A PostToolUse (post) or a PostToolUseFailure with is_interrupt (failure) of the
    call; lost: another process holds the lock of the state, and the event is not
    recorded. An event with NO_KEY is not recorded either: its mark has no input."""
    more = ({"duration_ms": 5, "tool_response": {"ok": True}} if kind == "post"
            else {"error": "Error: failed", "is_interrupt": True})
    if not lost:
        r = x.hook(kind, AFTER[kind][0], tool, tid, now, tool_input, **more)
        assert r.returncode == (2 if tool_input is NO_KEY else 0), r.stderr
        return r
    import fcntl
    wait, x.config["check_timeout_seconds"] = x.config["check_timeout_seconds"], 0.2
    x.write_config()
    try:
        with open(x.state_dir / "lock", "a") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            r = x.hook(kind, AFTER[kind][0], tool, tid, now, tool_input, **more)
    finally:
        x.config["check_timeout_seconds"] = wait
        x.write_config()
    assert r.returncode == 2, r.stderr
    return r


def r1_settle(x, at=T1, now="2026-11-13T11:00:00Z", *more):
    """resolve c1 --executed --at AT when the gate waits for it (the call pending, unknown
    or in conflict, or a mark): (exit code, standard error without its last newline), or
    None."""
    st = x.state()
    if not (st["pending"] or st["unknown"] or st["conflicts"] or mark_names(x)):
        return None
    r = x.run(["resolve", "c1", "--executed", "--at", at, *more], now=now)
    return r.returncode, r.stderr.rstrip("\n")


def r1_after(x, now="2026-11-13T12:00:00Z"):
    """The exit code of the next payment, the data and the input of the entry of c1, and
    the sentences of the events "data not known" of the journal."""
    entry = next(e for e in x.state()["history"] if e["tool_use_id"] == "c1")
    said = [y["why"] for y in x.log() if y["event"] == "data not known"]
    return x.pre(PAY, "n1", now, DECIDED)[0], entry["data"], entry["tool_input"], said


@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_a_call_executed_with_another_input(tmp_path, tool_input, other):
    """R1, one input: decided with 0.02 and executed with 9 (a PostToolUse with another input,
    then resolve --executed): the entry has the input 9 and no amount, which is the summand of
    the total, so the next payment is held until the call leaves the window; resolve prints
    the sentence, which the journal has. With the input decided, its keys in another order:
    the data stay, and the payment is allowed. A gate that puts the call into the history with
    the data of the decision fails it."""
    x = spent_mandate(tmp_path)
    r1_event(x, "post", tool_input, T1)
    if other:
        assert r1_settle(x) == (0, OTHER_SAID)
        assert r1_after(x) == (2, {}, OTHER, [OTHER_SAID])
        assert x.pre(PAY, "n2", "2026-11-14T09:21:00Z", DECIDED)[0] == 0  # out of the window
    else:
        assert r1_settle(x) is None
        assert r1_after(x) == (0, KEPT, SAME, [])


@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_the_other_data_of_the_entry_stay(tmp_path, tool_input, other):
    """R1: the entry of a call executed with another input loses only the summands of the
    totals; a factor that no SUM or TOTAL adds (listed) stays, since an arrive entry takes the
    data of the entry before it, after resolve --executed. With the input decided, both stay.
    A gate that empties the data fails it."""
    x = effect_mandate(tmp_path, SPENT[0] + ";\n  agent MUST_NOT pay WHEN NOT listed",
                       SPENT[1] + ",\n  listed : Boolean METADATA", SPENT[2],
                       answers={"amount": "0.02", "listed": True})
    assert x.pre(PAY, "c1", "2026-11-13T09:20:00Z", DECIDED) == (0, "")
    r1_event(x, "post", tool_input, T1)
    listed = {"listed": {"bool": True}}
    if other:
        assert r1_settle(x) == (0, OTHER_SAID)
        assert r1_after(x) == (2, listed, OTHER, [OTHER_SAID])
    else:
        assert r1_after(x) == (0, dict(KEPT, **listed), SAME, [])


@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_case_1_a_second_posttooluse_with_the_input_decided(tmp_path, tool_input, other):
    """R1, case 1: a PostToolUse with 9 makes the call unknown, and a later one with the input
    decided puts it into the history; which of the two was executed is not known: the input of
    the entry is null and the amount goes. With the input decided twice, the second is the
    conflict of today, and the data stay."""
    x = spent_mandate(tmp_path)
    r1_event(x, "post", tool_input, T1)
    r1_event(x, "post", DECIDED, T2)
    if other:
        assert r1_settle(x) is None
        assert r1_after(x) == (2, {}, None, [NONE_SAID])
    else:
        assert x.state()["conflicts"]["c1"]["why"] == IN_HISTORY
        assert r1_settle(x) == (0, "")
        assert r1_after(x) == (0, KEPT, SAME, [])


@pytest.mark.parametrize("in_conflict", [False, True], ids=["in the history", "in conflict"])
@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_case_2_a_posttooluse_for_a_call_in_the_history(tmp_path, tool_input, other,
                                                         in_conflict):
    """R1, case 2: the call is in the history (and, in_conflict, in conflict already), and a
    PostToolUse with 9 comes: the entry has the input null and no amount before the conflict is
    recorded, whose reason says that the host module took one input. With the input decided the
    reason is that of today, and the data stay."""
    x = spent_mandate(tmp_path)
    r1_event(x, "post", DECIDED, T1)
    if in_conflict:
        r1_event(x, "post", DECIDED, T2)
    r1_event(x, "post", tool_input, T3)
    why = x.state()["conflicts"]["c1"]["why"]
    first_reason = IN_HISTORY + "; " if in_conflict else ""
    if other:
        assert why == first_reason + IN_HISTORY + " with another input; " + ONE_SAID
        assert r1_settle(x) == (0, "")
        assert r1_after(x) == (2, {}, None, [NONE_SAID])
    else:
        assert why == first_reason + IN_HISTORY
        assert r1_settle(x) == (0, "")
        assert r1_after(x) == (0, KEPT, DECIDED, [])


FAILURE_CASES = ["pending", "pending, the module answers outcome", "after the time",
                 "after a failure with the input decided", "in the history",
                 "recorded as not executed by outcome"]


@pytest.mark.parametrize("case", FAILURE_CASES)
@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_case_3_a_failure_after_which_the_call_may_have_run(tmp_path, tool_input, other, case):
    """R1, case 3: a PostToolUseFailure with is_interrupt and the input 9, of a pending call (also
    when the host module has outcome, which is then not asked), of a call unknown after
    pending_timeout_seconds or after a failure with the input decided, of a call in the history,
    and of a call that outcome had answered not executed: the next payment is held, after
    resolve, by the total without its summand. With the input decided, its keys in another order,
    all stays as today, and the payment is allowed."""
    x = spent_mandate(tmp_path, pending_timeout_seconds=600 if case == "after the time" else 10 ** 6)
    if "outcome" in case:
        module = x.tmp / "scripted_host.py"
        module.write_text(module.read_text(encoding="utf-8") + NOT_EXECUTED, encoding="utf-8")
    if case == "after a failure with the input decided":
        r1_event(x, "failure", DECIDED, T1)
    elif case == "in the history":
        r1_event(x, "post", DECIDED, T1)
    elif case == "recorded as not executed by outcome":
        r1_event(x, "failure", DECIDED, T1)
        assert "c1" in x.state()["not_executed"]
    at = "2026-11-13T09:40:00Z" if case == "after the time" else T2
    r1_event(x, "failure", tool_input, at)
    st, lines = x.state(), [y for y in x.log() if y["event"] == "failure with another input"]
    if not other:
        assert lines == []
        if case == "pending, the module answers outcome":  # asked, as today
            assert "c1" in st["not_executed"]
        if case in ("pending, the module answers outcome", "recorded as not executed by outcome"):
            assert x.pre(PAY, "n1", "2026-11-13T12:00:00Z", DECIDED)[0] == 0
            return
        assert r1_settle(x, at=T2) in ((0, ""), None)
        assert r1_after(x) == (0, KEPT, x.state()["history"][0]["tool_input"], [])
        return
    if case == "in the history":
        assert st["conflicts"]["c1"]["why"] == (
            "a PostToolUseFailure came for a call already in the history with another input; "
            + ONE_SAID)
        assert r1_settle(x, at=T2) == (0, "")
        assert r1_after(x) == (2, {}, None, [NONE_SAID])
        return
    assert st["unknown"]["c1"]["post_input"] == OTHER
    if case == "recorded as not executed by outcome":
        assert st["unknown"]["c1"]["why"] == ("a PostToolUseFailure with another input came for a "
                                              "call recorded as not executed")
    assert len(lines) == (0 if case.startswith("pending") else 1)
    assert x.pre(PAY, "n0", "2026-11-13T10:30:00Z", DECIDED)[0] == 2  # unknown: the module is not asked
    assert "c1" in x.state()["unknown"]
    # A failure with the input decided is one of two inputs, unless an outcome came after it.
    two = case == "after a failure with the input decided"
    assert r1_settle(x, at=T2) == (0, NONE_SAID if two else OTHER_SAID)
    assert r1_after(x) == (2, {}, None if two else OTHER, [NONE_SAID if two else OTHER_SAID])


@pytest.mark.parametrize("before", ["pending", "recorded", "in conflict"])
@pytest.mark.parametrize("order", ["the input decided first", "the other first"])
@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_two_events_not_recorded(tmp_path, tool_input, other, order, before):
    """R1, marks: two PostToolUse of a pending call, one with the input decided and one with 9,
    in both orders, neither recorded; the same after the input decided was recorded, and after
    a conflict on it. Each makes a mark of its own, which holds the next payment; resolve
    --executed reads both: the input of the entry is null, the amount goes, and resolve prints
    the sentence (and, for a call in the history, the line on the total of the host module).
    With the input decided twice the data stay."""
    x = spent_mandate(tmp_path)
    if before != "pending":
        r1_event(x, "post", DECIDED, "2026-11-13T09:20:00.5Z")
    if before == "in conflict":
        r1_event(x, "post", DECIDED, "2026-11-13T09:20:00.7Z")
    inputs = [DECIDED, tool_input] if order == "the input decided first" else [tool_input, DECIDED]
    for at, tool_input_ in zip((T1, T2), inputs):
        r1_event(x, "post", tool_input_, at, lost=True)
    names = mark_names(x)
    assert len(names) == 2 and re.fullmatch(rf"{sha('c1')}\.post", names[0]) and \
        re.fullmatch(rf"{sha('c1')}\.post-[0-9a-f]{{16}}", names[1]), names
    assert x.pre(PAY, "n0", "2026-11-13T10:30:00Z", DECIDED)[0] == 2
    said = r1_settle(x)
    assert mark_names(x) == []
    if other:
        assert said == (0, NONE_SAID if before == "pending" else TWO_SAID)
        assert r1_after(x) == (2, {}, None, [NONE_SAID])
    else:
        assert said == (0, "")
        assert r1_after(x)[:2] == (0, KEPT)


@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_a_posttooluse_recorded_and_one_not(tmp_path, tool_input, other):
    """R1, marks: a PostToolUse with 9 is recorded (the call is unknown), and one with the
    input decided is not: resolve reads the mark and the post_input of the record, two inputs.
    With the input decided twice the data stay."""
    x = spent_mandate(tmp_path)
    r1_event(x, "post", tool_input, T1)
    r1_event(x, "post", DECIDED, T2, lost=True)
    if other:
        assert r1_settle(x) == (0, NONE_SAID)
        assert r1_after(x) == (2, {}, None, [NONE_SAID])
    else:
        assert r1_settle(x) == (0, "")
        assert r1_after(x) == (0, KEPT, SAME, [])


@pytest.mark.parametrize("events, said", [
    pytest.param([NO_KEY], NONE_SAID, id="one event without its input"),
    pytest.param([DECIDED, NO_KEY], NONE_SAID, id="the input decided and an event without input"),
    pytest.param([DECIDED, SAME], "", id="the input decided twice")])
def test_r1_an_event_without_its_input(tmp_path, events, said):
    """R1, marks: an event whose input the gate cannot write has an input of its own, null:
    alone, the input of the entry is not known; beside the input decided, two inputs came. In
    both the amount goes and the payment is held. With the input decided twice the data
    stay."""
    x = spent_mandate(tmp_path)
    for at, tool_input in zip((T1, T2), events):
        r1_event(x, "post", tool_input, at, lost=tool_input is not NO_KEY)
    assert r1_settle(x) == (0, said)
    if said:
        assert r1_after(x) == (2, {}, None, [NONE_SAID])
    else:
        assert r1_after(x)[:2] == (0, KEPT)


@pytest.mark.parametrize("events, given, expected", [
    pytest.param([DECIDED, OTHER], DECIDED, (2, {}, DECIDED, [OTHER_SAID]), id="two inputs"),
    pytest.param([NO_KEY], SAME, (0, KEPT, SAME, []), id="one event without its input")])
def test_r1_the_operator_gives_the_input(tmp_path, events, given, expected):
    """R1, --input FILE: with two inputs the operator answers for the input; the entry and the
    fact have it, the entry loses the amount all the same, and the sentence is the first one.
    For one event without its input, given as the input decided, the data stay."""
    x = spent_mandate(tmp_path)
    for at, tool_input in zip((T1, T2), events):
        r1_event(x, "post", tool_input, at, lost=tool_input is not NO_KEY)
    path = tmp_path / "given.json"
    path.write_text(json.dumps(given), encoding="utf-8")
    said = expected[3][0] if expected[3] else ""
    assert r1_settle(x, T1, "2026-11-13T11:00:00Z", "--input", str(path)) == (0, said)
    assert r1_after(x) == expected
    assert [f["tool_input"] for f in x.facts()] == [given]


@pytest.mark.parametrize("second", ["failure", "a PostToolUse that is not recorded"])
def test_r1_the_operator_gives_the_input_after_a_failure_with_the_input_decided(tmp_path, second):
    """R1, --input FILE: a failure with the input decided, after which the call may have run, and an
    event with another input are two inputs. So the operator answers for the input, TIME may be
    later than the PostToolUse of the mark, and the entry loses the amount all the same. A gate that
    does not take the failure for one of the two refuses --input, or TIME."""
    x = spent_mandate(tmp_path)
    r1_event(x, "failure", DECIDED, T1)
    r1_event(x, "failure" if second == "failure" else "post", OTHER, T2, lost=second != "failure")
    path = tmp_path / "given.json"
    path.write_text(json.dumps(DECIDED), encoding="utf-8")
    assert r1_settle(x, T3, "2026-11-13T11:00:00Z", "--input", str(path)) == (0, OTHER_SAID)
    assert r1_after(x) == (2, {}, DECIDED, [OTHER_SAID])
    assert [f["tool_input"] for f in x.facts()] == [DECIDED]


@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_a_second_event_while_the_first_is_recorded(tmp_path, tool_input, other):
    """R1, marks: the PostToolUse with the input decided is being recorded (the host module
    takes the fact slowly) when a second one comes, which does not get the lock: it makes a
    mark of its own and is not recorded; the first removes its own mark only. The mark holds
    the next payment; resolve reads it: with 9 the data go."""
    import threading
    x = spent_mandate(tmp_path)
    module, started = x.tmp / "scripted_host.py", x.tmp / "started"
    code = module.read_text(encoding="utf-8")
    module.write_text(code + "\n\ndef executed(fact, options):\n    import time\n"
                      f"    open({str(started)!r}, 'w').close()\n    time.sleep(4)\n",
                      encoding="utf-8")
    x.config["check_timeout_seconds"] = 0.2
    x.write_config()
    first_event = {}
    t = threading.Thread(target=lambda: first_event.update(
        r=x.hook("post", "PostToolUse", PAY, "c1", T1, DECIDED, duration_ms=5, tool_response={})))
    t.start()
    end = time.monotonic() + 30
    while not started.exists() and time.monotonic() < end:
        time.sleep(0.05)
    second = x.hook("post", "PostToolUse", PAY, "c1", T2, tool_input, duration_ms=5,
                    tool_response={})
    t.join()
    module.write_text(code, encoding="utf-8")
    x.config["check_timeout_seconds"] = 60
    x.write_config()
    assert (first_event["r"].returncode, second.returncode) == (0, 2)
    assert len(mark_names(x)) == 1
    assert x.pre(PAY, "n0", "2026-11-13T10:30:00Z", DECIDED)[0] == 2
    if other:
        assert r1_settle(x) == (0, TWO_SAID)
        assert r1_after(x) == (2, {}, None, [NONE_SAID])
    else:
        assert r1_settle(x) == (0, "")
        assert r1_after(x)[:2] == (0, KEPT)


@pytest.mark.parametrize("amounts, said", [
    pytest.param([1, 2, 3, 4, 5, 6], NONE_SAID, id="six inputs"),
    pytest.param([0.02] * 6, "", id="the input decided six times")])
def test_r1_six_events_at_one_moment_each_with_its_mark(tmp_path, amounts, said):
    """R1, marks: six PostToolUse of one call at one moment, none of which gets the lock: each
    makes a mark of its own, with its input; resolve reads all six."""
    import fcntl
    import threading
    x = spent_mandate(tmp_path)
    x.config["check_timeout_seconds"] = 0.3
    x.write_config()
    with open(x.state_dir / "lock", "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        ts = [threading.Thread(target=x.hook, args=("post", "PostToolUse", PAY, "c1", T1,
                                                    {"to": "acme", "amount": a}),
                               kwargs={"duration_ms": 5, "tool_response": {}}) for a in amounts]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
    x.config["check_timeout_seconds"] = 60
    x.write_config()
    names = mark_names(x)
    marked = sorted(json.loads((x.state_dir / "unrecorded" / n).read_text())["tool_input"]["amount"]
                    for n in names)
    assert len(names) == 6 and marked == sorted(amounts)
    assert r1_settle(x) == (0, said)
    assert r1_after(x)[:2] == ((2, {}) if said else (0, KEPT))


def r1_resolve(x, at, now="2026-11-13T17:30:00Z"):
    return x.run(["resolve", "c1", "--executed", "--at", at], now=now)


@pytest.mark.parametrize("lost", ["both", "the first", "the second"])
@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_the_input_decided_in_the_morning_and_another_in_the_evening(tmp_path, tool_input,
                                                                       other, lost):
    """R1, --at: the input decided at 09:20:01 and 9 at 17:00, both lost, or only the first, or
    only the second: --at 17:00 is taken, since the other input may have run then, and a payment
    the next morning is held, the entry still in the window. With the input decided twice,
    --at 17:00 is later than the first PostToolUse of a mark came, as today, unless the mark is
    the evening one; the payment the next morning is allowed."""
    x = spent_mandate(tmp_path, pending_timeout_seconds=10 ** 6)
    r1_event(x, "post", DECIDED, T1, lost=lost in ("both", "the first"))
    r1_event(x, "post", tool_input, EVENING, lost=lost in ("both", "the second"))
    r = r1_resolve(x, EVENING)
    if other:
        assert r.returncode == 0, r.stderr
        assert x.state()["history"][0]["executed"] == triel_host.exact(triel_host.seconds(EVENING))
        assert x.pre(PAY, "n1", NEXT_MORNING, DECIDED)[0] == 2
        return
    if lost != "the second":
        assert (r.returncode, first(r)) == (2, held(
            f"--at {EVENING} is later than the PostToolUse of the call c1 came")), r.stderr
        r = r1_resolve(x, T1)
    assert r.returncode == 0, r.stderr
    assert x.pre(PAY, "n1", NEXT_MORNING, DECIDED)[0] == 0


@pytest.mark.parametrize("in_conflict", [False, True], ids=["in the history", "in conflict"])
@pytest.mark.parametrize("tool_input, other", PAIRS)
def test_r1_a_time_earlier_than_the_entry_does_not_move_it(tmp_path, tool_input, other, in_conflict):
    """R1, --at: the input decided recorded at 17:00 (twice: in conflict), and a mark with 9 at
    17:00:02; resolve --executed --at 09:20:01: the entry keeps 17:00, since the other input may
    have run then, and a payment the next morning is held. With the input decided, the entry of
    a conflict moves to 09:20:01 as today, and the payment is allowed."""
    x = spent_mandate(tmp_path, pending_timeout_seconds=10 ** 6)
    r1_event(x, "post", DECIDED, EVENING)
    if in_conflict:
        r1_event(x, "post", DECIDED, "2026-11-13T17:00:01Z")
    before = x.state()["history"][0]["executed"]
    r1_event(x, "post", tool_input, "2026-11-13T17:00:02Z", lost=True)
    r = r1_resolve(x, T1)
    assert r.returncode == 0, r.stderr
    executed = x.state()["history"][0]["executed"]
    if other:
        assert executed == before
        assert x.pre(PAY, "n1", NEXT_MORNING, DECIDED)[0] == 2
    else:
        assert executed == (triel_host.exact(triel_host.seconds(T1)) if in_conflict else before)
        assert x.pre(PAY, "n1", NEXT_MORNING, DECIDED)[0] == 0


@pytest.mark.parametrize("tool_input, other", [pytest.param(NO_KEY, True, id="without input"),
                                               pytest.param(SAME, False, id="the same input")])
def test_r1_two_events_without_input_and_at_the_second(tmp_path, tool_input, other):
    """R1, --at: two events without input, at 09:20:01 and at 17:00, count as two inputs: --at
    17:00 is taken, and a payment the next morning is held. Two events with the input decided:
    --at 17:00 is later than the first came, as today."""
    x = spent_mandate(tmp_path, pending_timeout_seconds=10 ** 6)
    r1_event(x, "post", tool_input, T1, lost=True)
    r1_event(x, "post", tool_input, EVENING, lost=True)
    r = r1_resolve(x, EVENING)
    if other:
        assert r.returncode == 0, r.stderr
        assert x.pre(PAY, "n1", NEXT_MORNING, DECIDED)[0] == 2
    else:
        assert r.returncode == 2 and "is later than the PostToolUse of the call c1 came" in r.stderr


@pytest.mark.parametrize("events, facts", [
    pytest.param([(OTHER, False), (DECIDED, False)], [None], id="9 and then the input decided"),
    pytest.param([(DECIDED, True), (OTHER, True)], [None], id="both lost"),
    pytest.param([(OTHER, False), (DECIDED, True)], [None], id="9 recorded, the input decided lost"),
    pytest.param([(SAME, False), (DECIDED, True)], [SAME], id="the same input recorded and lost"),
    pytest.param([(SAME, True), (DECIDED, True)], [SAME], id="the same input lost twice")])
def test_r1_the_inputs_of_the_facts_that_the_host_module_got(tmp_path, events, facts):
    """R1: a fact that the host module has not got yet has the input null when two inputs came,
    so that a total that the module keeps itself has no value either; with one input it has
    that input."""
    x = spent_mandate(tmp_path)
    for at, (tool_input, lost) in zip((T1, T2), events):
        r1_event(x, "post", tool_input, at, lost=lost)
    r1_settle(x)
    assert [f["tool_input"] for f in x.facts()] == facts


@pytest.mark.parametrize("events, held_after, told", [
    pytest.param([("0.04", False), ("0.02", False)], True, False, id="0.04 then 0.02"),
    pytest.param([("0.04", True), ("0.02", True)], True, False, id="0.04 and 0.02 lost"),
    pytest.param([("0.02", False), ("0.04", False)], None, True, id="0.02 then 0.04"),
    pytest.param([("0.02", False), ("0.04", True)], None, True, id="0.02 then 0.04 lost"),
    pytest.param([("0.04", True), ("0.02", False)], None, True, id="0.04 lost then 0.02"),
    pytest.param([("0.02", False), ("0.02", False)], False, False, id="0.02 twice"),
    pytest.param([("0.02", True), ("0.02", True)], False, False, id="0.02 twice lost")])
def test_r1_the_example_mandate_whose_module_keeps_the_total_of_the_day(tmp_path, events, held_after,
                                                                       told):
    """R1, the example mandate (limit 0.05 a day, kept by the host module): a payment decided
    with 0.02 and executed with 0.04 and then 0.02, recorded or lost: the module got no input
    or none at all, and the next payment of 0.02 is held. When the module took 0.02 first, the
    operator is told to give it the other with record-effect, by the reason of the conflict or
    by resolve. With 0.02 twice the next payment is allowed and nobody is told."""
    inputs = {a: dict(INVOICE[2], amount=a) for a in ("0.02", "0.04")}
    other = dict(INVOICE[3], amount="0.02")
    x = Example(tmp_path, approvals=[approval("B1", inputs["0.02"])])
    assert x.decide(PAY, "c1", T0, inputs["0.02"])[0] == 0
    for at, (amount, lost) in zip(("2026-11-13T09:10:01Z", "2026-11-13T09:10:02Z"), events):
        r1_event(x, "post", inputs[amount], at, lost=lost)
    st = x.state()
    said = st["conflicts"].get("c1", {}).get("why", "")
    if st["unknown"] or st["conflicts"] or st["pending"] or mark_names(x):
        r = x.run(["resolve", "c1", "--executed", "--at", "2026-11-13T09:10:01Z"],
                  now="2026-11-13T15:00:00Z")
        assert r.returncode == 0, r.stderr
        said += r.stderr
    assert ("gate.py record-effect" in said) == told, said
    x.add(dict(approval("B3", other), granted="2026-11-13T15:55:00Z"))
    code, terms, _ = x.decide(PAY, "c2", "2026-11-13T16:00:00Z", other)
    if held_after is not None:
        assert (code, terms) == ((2, [5]) if held_after else (0, []))


@pytest.mark.parametrize("marked, stays", [
    pytest.param([OTHER], True, id="one mark with 9"),
    pytest.param([DECIDED, OTHER], True, id="two marks"),
    pytest.param([NO_KEY], True, id="a mark without input"),
    pytest.param([SAME], False, id="a mark with the same input")])
def test_r1_the_host_module_denies_a_conflict_of_its_own_with_marks(tmp_path, marked, stays):
    """R1: the host module does not take the fact of the input decided (a conflict of the module
    alone); then events of the call are not recorded; at resolve --executed the module answers
    that the call was not executed: of the input it got. With a mark of another input, or
    without input, the conflict stays, exit 2 with the three reasons, nothing changes and the
    marks stay. With the same input the call leaves the history, as before."""
    x = spent_mandate(tmp_path)
    module = x.tmp / "scripted_host.py"
    code = module.read_text(encoding="utf-8")
    module.write_text(code + RAISES, encoding="utf-8")
    r1_event(x, "post", DECIDED, T1)
    assert x.state()["conflicts"]["c1"].get("module_only") is True
    for at, tool_input in zip((T2, T3), marked):
        r1_event(x, "post", tool_input, at, lost=tool_input is not NO_KEY)
    names = mark_names(x)
    module.write_text(code + DENIES, encoding="utf-8")
    before = x.state()
    r = x.run(["resolve", "c1", "--executed", "--at", T1], now="2026-11-13T11:00:00Z")
    if stays:
        assert (r.returncode, r.stderr.splitlines()) == (2, [
            held("the host module says that the call was not executed: no reason given"),
            "  an event of the call c1 that was not recorded has another input or is of another tool",
            "  the conflict on the call c1 stays; gate.py resolve c1 --drop-mark removes the mark"])
        assert x.state() == before and mark_names(x) == names
        assert x.pre(PAY, "n1", "2026-11-13T12:00:00Z", DECIDED)[0] == 2
    else:
        assert r.returncode == 0, r.stderr
        assert x.state()["history"] == [] and "c1" in x.state()["not_executed"]


def test_r1_the_host_module_denies_with_marks_of_the_same_arguments(tmp_path):
    """R1, an action with arguments: transfer(1) decided; the host module does not take the
    fact at PostToolUse (a conflict of the module alone); two events of the call are not
    recorded, the input of the entry and another input with the same arguments; at resolve
    --executed the module answers that the call was not executed: of the input it got. The
    other input may have run: the conflict stays, exit 2, the call stays in the history, and
    the next transfer(1) is held. A gate that looks only at the first mark lets the call
    leave the history, and fails here."""
    import test_gate_args as A
    x = A.Mandate(tmp_path, "agent MUST_NOT transfer(1) WHEN 1 <= to_1;\n"
                  "  agent MUST_NOT transfer(2) WHEN 1 <= to_2", A.COUNTS)
    assert x.run(["activate"], now=A.ACT).returncode == 0
    assert x.hook("pre", "PreToolUse", A.TRANSFER, "c1", "2026-11-13T09:20:00Z",
                  {"amount": 1}).returncode == 0
    module = x.tmp / "scripted_host.py"
    code = module.read_text(encoding="utf-8")
    module.write_text(code + RAISES, encoding="utf-8")
    r1_event(x, "post", {"amount": 1}, T1, tool=A.TRANSFER)
    assert x.state()["conflicts"]["c1"].get("module_only") is True
    for at, tool_input in zip((T2, T3), ({"amount": 1}, {"amount": 1, "memo": "y"})):
        r1_event(x, "post", tool_input, at, lost=True, tool=A.TRANSFER)
    module.write_text(code + DENIES, encoding="utf-8")
    r = x.run(["resolve", "c1", "--executed", "--at", T1], now="2026-11-13T11:00:00Z")
    module.write_text(code, encoding="utf-8")
    st = x.state()
    assert r.returncode == 2, r.stderr
    assert "c1" in st["conflicts"] and len(st["history"]) == 1
    r = x.hook("pre", "PreToolUse", A.TRANSFER, "c2", "2026-11-13T11:05:00Z", {"amount": 1})
    assert r.returncode == 2, r.stderr


@pytest.mark.parametrize("tool, stays", [pytest.param("DOUBLE", True, id="another tool"),
                                         pytest.param("CLICK", False, id="the same tool")])
def test_r1_the_host_module_denies_with_a_mark_of_another_tool_of_a_mapped_server(tmp_path, tool,
                                                                                stays):
    """R1, a mapped server: the module does not take the left_click; a PostToolUse of the
    double_click with the same input is not recorded; at resolve --executed the module answers
    not executed: the conflict stays, since the other tool may have run. A mark of the same tool
    lets the call leave the history."""
    import fcntl
    import test_gate_mapped as M
    x = M.desk(tmp_path)
    code = x.module.read_text(encoding="utf-8").split("\ndef executed(")[0]
    assert x.pre(M.CLICK, "c1", M.at(0)) == (0, "")
    x.module.write_text(code + RAISES, encoding="utf-8")
    x.post(M.CLICK, "c1", M.at(1))
    x.config["check_timeout_seconds"] = 0.2
    x.write_config()
    with open(x.state_dir / "lock", "a") as f:
        fcntl.flock(f, fcntl.LOCK_EX)
        assert x.post(getattr(M, tool), "c1", M.at(2)).returncode == 2
    x.config["check_timeout_seconds"] = 60
    x.write_config()
    x.module.write_text(code + DENIES, encoding="utf-8")
    r = x.run(["resolve", "c1", "--executed", "--at", M.at(1)], now=M.at(60))
    if stays:
        assert r.returncode == 2 and "is of another tool" in r.stderr, r.stderr
        assert len(x.state()["history"]) == 1 and "c1" in x.state()["conflicts"]
    else:
        assert r.returncode == 0, r.stderr
        assert x.state()["history"] == []


@pytest.mark.parametrize("tool, other", [pytest.param("DOUBLE", False, id="another tool, the same input"),
                                         pytest.param("CLICK", True, id="the same tool, another input")])
def test_r1_case_2_a_mapped_server(tmp_path, tool, other):
    """R1, case 2, a mapped server: the left_click c1 is in the history, and a PostToolUse comes
    for it. Of the double_click with the same input: the reason of the conflict is that of today,
    and the entry keeps its input and its data (the tool alone is not another input). Of the
    left_click with another input: the entry has the input null, and the reason says that the host
    module took one input."""
    import test_gate_mapped as M
    x = M.desk(tmp_path)
    assert x.pre(M.CLICK, "c1", M.at(0)) == (0, "")
    assert x.post(M.CLICK, "c1", M.at(1)).returncode == 0
    before = x.history("c1")
    moved = dict(M.POINT, coordinate=[10, 10])
    assert x.post(getattr(M, tool), "c1", M.at(2), moved if other else None).returncode == 0
    why = x.state()["conflicts"]["c1"]["why"]
    if other:
        assert why == IN_HISTORY + " with another input; " + ONE_SAID
        assert x.history("c1")["tool_input"] is None
    else:
        assert why == IN_HISTORY and x.history("c1") == before


@pytest.mark.parametrize("events, held_after", [
    pytest.param([(1, False), (2, False)], True, id="1 and then 2, both recorded"),
    pytest.param([(1, False), (2, True)], True, id="only the first recorded"),
    pytest.param([(2, False), (1, False)], True, id="2 and then 1"),
    pytest.param([(1, True), (2, True)], True, id="both lost"),
    pytest.param([(1, False), (1, True)], False, id="1 twice")])
def test_r1_an_action_with_arguments(tmp_path, events, held_after):
    """R1, an action with arguments: a limit of one transfer(2) in an hour, transfer(1)
    decided; the events say 1 and 2: the entry is null, its arguments are unknown, and a
    transfer(2) is held (a limit on the action with the other arguments would not see it).
    The events say 1 twice: a transfer(2) is allowed."""
    import test_gate_args as A
    x = A.Mandate(tmp_path, "agent MUST_NOT transfer(2) WHEN to_2 >= 1;\n"
                  "  agent MUST_NOT transfer(1) WHEN to_1 >= 9", A.COUNTS)
    assert x.run(["activate"], now=A.ACT).returncode == 0
    assert x.hook("pre", "PreToolUse", A.TRANSFER, "c1", "2026-11-13T09:20:00Z",
                  {"amount": 1}).returncode == 0
    for at, (n, lost) in zip((T1, T2), events):
        r1_event(x, "post", {"amount": n}, at, lost=lost, tool=A.TRANSFER)
    st = x.state()
    if st["unknown"] or st["conflicts"] or mark_names(x):
        r = x.run(["resolve", "c1", "--executed", "--at", T1], now="2026-11-13T11:00:00Z")
        assert r.returncode == 0, r.stderr
    r = x.hook("pre", "PreToolUse", A.TRANSFER, "c2", "2026-11-13T11:10:00Z", {"amount": 2})
    assert r.returncode == (2 if held_after else 0), r.stderr
    assert ("has unknown arguments" in r.stderr) == held_after


def test_r1_two_events_with_the_same_arguments_and_two_memos(tmp_path):
    """R1, an action with arguments: transfer(1) decided, two PostToolUse with the amount 1 and
    two memos: the inputs are two, the arguments the same; the entry keeps the first input, and
    a transfer(2) is allowed."""
    import test_gate_args as A
    x = A.Mandate(tmp_path, "agent MUST_NOT transfer(2) WHEN to_2 >= 1;\n"
                  "  agent MUST_NOT transfer(1) WHEN to_1 >= 9", A.COUNTS)
    assert x.run(["activate"], now=A.ACT).returncode == 0
    assert x.hook("pre", "PreToolUse", A.TRANSFER, "c1", "2026-11-13T09:20:00Z",
                  {"amount": 1}).returncode == 0
    for at, memo in zip((T1, T2), ("rent", "deposit")):
        r1_event(x, "post", {"amount": 1, "memo": memo}, at, tool=A.TRANSFER)
    st = x.state()
    if st["unknown"] or st["conflicts"]:
        assert x.run(["resolve", "c1", "--executed", "--at", T1],
                     now="2026-11-13T11:00:00Z").returncode == 0
    assert x.state()["history"][0]["tool_input"] == {"amount": 1, "memo": "rent"}
    r = x.hook("pre", "PreToolUse", A.TRANSFER, "c2", "2026-11-13T11:10:00Z", {"amount": 2})
    assert r.returncode == 0, r.stderr


def test_r1_the_operator_gives_the_input_of_two_with_the_same_arguments(tmp_path):
    """R1, --input FILE with two inputs whose arguments are the same: the gate has an input for
    the entry (the first), and --input is taken all the same, since two inputs came; the entry
    and the fact have the input of FILE, and resolve prints the first sentence. A gate that
    takes --input only for a call whose input it does not have refuses it, and fails here, and
    so does one that gives the host module null for two inputs also then."""
    import test_gate_args as A
    x = A.Mandate(tmp_path, "agent MUST_NOT transfer(2) WHEN to_2 >= 1;\n"
                  "  agent MUST_NOT transfer(1) WHEN to_1 >= 9", A.COUNTS)
    assert x.run(["activate"], now=A.ACT).returncode == 0
    assert x.hook("pre", "PreToolUse", A.TRANSFER, "c1", "2026-11-13T09:20:00Z",
                  {"amount": 1}).returncode == 0
    for at, memo in zip((T1, T2), ("rent", "deposit")):
        r1_event(x, "post", {"amount": 1, "memo": memo}, at, lost=True, tool=A.TRANSFER)
    given = {"amount": 1, "memo": "rent and deposit"}
    path = tmp_path / "given.json"
    path.write_text(json.dumps(given), encoding="utf-8")
    r = x.run(["resolve", "c1", "--executed", "--at", T1, "--input", str(path)],
              now="2026-11-13T11:00:00Z")
    assert (r.returncode, r.stderr) == (0, OTHER_SAID + "\n")
    assert x.state()["history"][0]["tool_input"] == given
    facts = (tmp_path / "facts.jsonl").read_text(encoding="utf-8").splitlines()
    assert [json.loads(f)["tool_input"] for f in facts] == [given]
    r = x.hook("pre", "PreToolUse", A.TRANSFER, "c2", "2026-11-13T11:10:00Z", {"amount": 2})
    assert r.returncode == 0, r.stderr


# --- A second activation after the state was lost (R9) ----------------------------------

LOST_SAID = ("the state of the mandate is lost: log.jsonl of state_dir is that of a mandate that "
             "was activated, and state.json is not there; put state.json back, or begin a new "
             "state_dir")
JOURNAL_EVENTS = ("activated", "allowed", "executed", "unknown", "not executed",
                  "resolved conflict", "breached")
NO_ACTIVATION = "the mandate has no activation: the operator runs gate.py activate"


def journal_only(tmp_path, lines):
    """A mandate whose state_dir has log.jsonl with these lines and no state.json."""
    x = Mandate(tmp_path, data={"approvals": []})
    x.state_dir.mkdir()
    (x.state_dir / "log.jsonl").write_text("".join(y + "\n" for y in lines), encoding="utf-8")
    return x


def files_of(x):
    """The files of state_dir with their bytes, and its folders by name."""
    return {n: (x.state_dir / n).read_bytes() if (x.state_dir / n).is_file() else "folder"
            for n in sorted(os.listdir(x.state_dir))}


def last_line(x):
    return json.loads((x.state_dir / "log.jsonl").read_text(encoding="utf-8").splitlines()[-1])


def r9_commands(x):
    """activate, pre, record-effect: the exit code and the first line of each, and whether
    activate and record-effect left state_dir as it was."""
    inp = x.tmp / "effect.json"
    inp.write_text("{}", encoding="utf-8")
    before = files_of(x)
    a = x.run(["activate"], now=ACT)
    a_same = files_of(x) == before
    if a.returncode == 0:  # back to no state, and the journal of before
        (x.state_dir / "state.json").unlink()
        shutil.rmtree(x.state_dir.with_name(x.state_dir.name + ".last"), ignore_errors=True)
        if "log.jsonl" in before:
            (x.state_dir / "log.jsonl").write_bytes(before["log.jsonl"])
        else:
            (x.state_dir / "log.jsonl").unlink()
    before = files_of(x)
    e = x.run(["record-effect", "e1", "--tool", PAY, "--input", str(inp)], now=T0)
    e_same = files_of(x) == before
    p = x.pre(PAY, "c1", T0, {"to": "acme"})
    return (a.returncode, first(a), a_same), (e.returncode, first(e), e_same), p


@pytest.mark.parametrize("event", JOURNAL_EVENTS)
def test_r9_a_journal_of_a_mandate_that_was_activated_without_its_state(tmp_path, event):
    """R9: state.json is not there and log.jsonl has a line with the event (after a line that
    cannot be read, which does not stop the reading): activate is refused with the message and
    writes nothing into state_dir; record-effect gives the same message and writes nothing; pre
    gives it in place of the advice to run activate, and the line held of the journal has it."""
    x = journal_only(tmp_path, ["not JSON", '{"event": "held"}',
                                json.dumps({"at": "1794560401", "event": event})])
    assert r9_commands(x) == ((2, held(LOST_SAID), True), (2, held(LOST_SAID), True),
                              (2, held(LOST_SAID)))
    assert (last_line(x)["event"], last_line(x)["reasons"]) == ("held", [LOST_SAID])


@pytest.mark.parametrize("lines", [
    pytest.param(None, id="no journal"),
    pytest.param(['{"event": "held"}', '{"event": "allowed tool"}', '{"event": "activated "}',
                  '{"event": ["activated"]}', '["activated"]', '"activated"', "not JSON"],
                 id="a journal without the seven events")])
def test_r9_a_journal_without_the_events_of_a_mandate_that_was_activated(tmp_path, lines):
    """R9, the border: without log.jsonl, or with one that has none of the seven events (an
    event with a space, an event in a list, a line that is not an object), pre and record-effect
    say what they say today, and activate begins the mandate."""
    x = journal_only(tmp_path, lines or [])
    if lines is None:
        (x.state_dir / "log.jsonl").unlink()
    activate, effect, pre = r9_commands(x)
    assert activate[0] == 0
    assert effect[:2] == pre == (2, held(NO_ACTIVATION))


def test_r9_the_state_lost_after_a_payment(tmp_path):
    """R9: a payment made, state.json lost: a second activate is refused, since it would begin
    an empty history and every limit at zero; pre holds with the message. The scripted host
    answers paid = 0 throughout, so the limit of the specification holds nothing here."""
    x = Mandate(tmp_path, *COUNTER_SPEC, host="scripted", answers={"paid": 0})
    assert x.run(["activate"], now=ACT).returncode == 0
    assert x.pre(PAY, "c1", T0, {"to": "acme"}) == (0, "")
    x.post(PAY, "c1", "2026-11-13T09:10:01Z", {"to": "acme"})
    (x.state_dir / "state.json").unlink()
    before = files_of(x)
    r = x.run(["activate"], now="2026-11-13T10:00:00Z")
    assert (r.returncode, first(r), files_of(x) == before) == (2, held(LOST_SAID), True)
    assert x.pre(PAY, "c2", "2026-11-13T10:01:00Z", {"to": "acme"}) == (2, held(LOST_SAID))


# --- A hidden character in the data (stage 2.6z) -------------------------------------------
#
# No hidden character stands in this file as itself: each is chr() of its code point.

WJ, SHY = chr(0x2060), chr(0xAD)
MALLORY = "mal" + WJ + "lory"
WJ_AT_4 = "has the hidden character U+2060 (WORD JOINER) at character 4 of the string"
SHY_AT_2 = "has the hidden character U+00AD (SOFT HYPHEN) at character 2 of the string"
UNTIL_NEW = "every later action is held until a new mandate"
WIRE_TOOL, NOTE_TOOL = "mcp__payments__wire", "mcp__payments__note"
WIRE = {"server": "payments", "tool_name": WIRE_TOOL, "subject": "agent", "action": "wire", "atomic": False,
        "args": [{"pointer": "/to", "type": "String"}, {"pointer": "/cents", "type": "Integer"}]}
NOTE = {"server": "payments", "tool_name": NOTE_TOOL, "subject": "agent", "action": "note", "atomic": True,
        "args": [{"pointer": "/text", "type": "String"}]}
PAYEE_SPEC = ('agent MUST_NOT pay WHEN payee == "mallory";\n  agent MUST_NOT inspect WHEN locked',
              "payee : String METADATA,\n  locked : Boolean METADATA")
COUNTED_SPEC = ('agent MUST_NOT pay WHEN n >= 2 OR payee == "mallory"', "payee : String METADATA",
                "n := COUNT ON agent pay WITHIN 1 HOUR")
WIRE_SPEC = ('agent MUST_NOT wire("mallory", 500) WHEN locked;\n  agent MUST_NOT pay WHEN locked',
             "locked : Boolean METADATA")


def wire_mandate(tmp_path):
    return effect_mandate(tmp_path, *WIRE_SPEC, actions=[WIRE, NOTE])


def history_held(tid, why):
    return held(f"the call {tid} in the history (agent wire) has unknown arguments: {why}; every action is held")


def test_hidden_a_value_is_held_with_its_place_and_the_right_value_goes_on(tmp_path):
    """A payee with U+2060, which the prohibition of "mallory" does not see, holds the payment
    with the path and the place on standard error; an inspection, which does not read the
    payee, is executed, and its record has no payee. The next payment with the right value is
    decided: blocked with "mallory", allowed with another. A gate that compares the value as it
    is allows the first payment and fails here."""
    x = effect_mandate(tmp_path, *PAYEE_SPEC, answers={"payee": "bob", "locked": False})
    x.answer({"payee": MALLORY, "locked": False})
    assert x.pre(PAY, "p1", "2026-11-13T09:10:00Z", {}) == (2, held("factor payee " + WJ_AT_4))
    assert x.pre(INSPECT, "i1", "2026-11-13T09:11:00Z", {}) == (0, "")
    x.post(INSPECT, "i1", "2026-11-13T09:11:01Z", {})
    assert [sorted(r["data"]) for r in x.state()["history"]] == [["locked"]]
    x.answer({"payee": "mallory", "locked": False})
    assert x.pre(PAY, "p2", "2026-11-13T09:12:00Z", {}) == (
        2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))
    x.answer({"payee": "bob", "locked": False})
    assert x.pre(PAY, "p3", "2026-11-13T09:13:00Z", {}) == (0, "")


def test_hidden_an_effect_with_a_hidden_character_in_a_factor_is_counted(tmp_path):
    """record-effect of a payment whose payee has U+00AD: exit 0, the effect is in the history
    without the payee, and the line names the factor and the place before what the check
    gives. The count has it: one payment more is allowed, the next is held (n >= 2). A gate
    that refuses the effect allows the second payment and fails here."""
    x = effect_mandate(tmp_path, *COUNTED_SPEC[:2], derived=COUNTED_SPEC[2], answers={"payee": "bob"})
    x.answer({"payee": "b" + SHY + "ob"})
    r = record_effect(x, PAY, "2026-11-13T09:10:00Z")
    assert r.stdout.startswith("recorded e1 agent pay at 2026-11-13T09:10:00Z: held: factor payee "
                               + SHY_AT_2 + "; "), r.stdout
    assert [(e["tool_use_id"], sorted(e["data"])) for e in x.state()["history"]] == [("e1", [])]
    x.answer({"payee": "bob"})
    assert x.pre(PAY, "p1", "2026-11-13T09:20:00Z", {}) == (0, "")
    x.post(PAY, "p1", "2026-11-13T09:20:01Z", {})
    assert x.pre(PAY, "p2", "2026-11-13T09:30:00Z", {}) == (
        2, held("triel check exit 3: BLOCK: monitor TERM 1 blocks the action"))


def test_hidden_an_effect_with_a_hidden_character_in_an_argument(tmp_path):
    """record-effect of a wire whose first argument has U+2060: exit 0, the effect is in the
    history with its input and the data of the factors, no trace is written, and the line says that every
    later action is held; the next payment is held with the call of the history. The same for
    agent note, which the specification does not name: its record is a tick, the line does not
    have the last words, and the payment is allowed. A gate that refuses the effect, or that
    does not hold after it, fails here."""
    x = wire_mandate(tmp_path)
    r = record_effect(x, WIRE_TOOL, "2026-11-13T09:10:00Z", tool_input={"to": MALLORY, "cents": 500})
    assert r.stdout == (f"recorded e1 agent wire at 2026-11-13T09:10:00Z: held: argument 1 of agent wire "
                        f"{WJ_AT_4}; {UNTIL_NEW}\n")
    assert [(e["tool_input"], e["data"]) for e in x.state()["history"]] == [
        ({"to": MALLORY, "cents": 500}, {"locked": {"bool": False}})]
    assert not (x.state_dir / "traces" / "e1.json").exists()
    assert x.pre(PAY, "p1", "2026-11-13T09:20:00Z", {}) == (
        2, history_held("e1", "argument 1 of agent wire " + WJ_AT_4))
    y = wire_mandate(tmp_path / "note")
    r = record_effect(y, NOTE_TOOL, "2026-11-13T09:10:00Z", tool_input={"text": "b" + SHY + "ob"})
    assert r.stdout == f"recorded e1 agent note at 2026-11-13T09:10:00Z: held: argument 1 of agent note {SHY_AT_2}\n"
    assert y.pre(PAY, "p1", "2026-11-13T09:20:00Z", {}) == (0, "")


def test_hidden_a_call_executed_with_a_hidden_character_in_an_argument(tmp_path):
    """A wire decided with the right argument and executed with U+2060 in it (a PostToolUse with
    another input, then resolve --executed): the record has the input executed, and the next
    payment is held with the call of the history. A gate that keeps the input decided fails
    here."""
    x = wire_mandate(tmp_path)
    assert x.pre(WIRE_TOOL, "c1", "2026-11-13T09:10:00Z", {"to": "mallory", "cents": 500}) == (0, "")
    x.post(WIRE_TOOL, "c1", "2026-11-13T09:10:01Z", {"to": MALLORY, "cents": 500})
    r = x.run(["resolve", "c1", "--executed", "--at", "2026-11-13T09:10:01Z"], now="2026-11-13T11:00:00Z")
    assert r.returncode == 0, r.stderr
    assert [e["tool_input"] for e in x.state()["history"]] == [{"to": MALLORY, "cents": 500}]
    assert x.pre(PAY, "p1", "2026-11-13T12:00:00Z", {}) == (
        2, history_held("c1", "argument 1 of agent wire " + WJ_AT_4))


def test_hidden_an_effect_after_a_record_with_unknown_arguments_is_recorded(tmp_path):
    """record-effect while a record of the history has unknown arguments, which the gate itself
    wrote: an effect with U+2060 in its argument, then a call executed with two inputs, none
    recorded, then resolve --executed. The effect of a wire with the right argument is
    recorded, exit 0, with empty data and no trace, and the line says that every action stays
    held; an effect with the hidden character too, with the reason of its own argument and the
    last words. Every action stays held. A gate that refuses the effect (exit 2) loses it and
    fails here."""
    x = wire_mandate(tmp_path)
    record_effect(x, WIRE_TOOL, "2026-11-13T09:10:00Z", tool_input={"to": MALLORY, "cents": 500})
    first = history_held("e1", "argument 1 of agent wire " + WJ_AT_4)[len(HELD):]
    readings = x.state()["readings"]
    r = record_effect(x, WIRE_TOOL, "2026-11-13T09:20:00Z", "e2", {"to": "bob", "cents": 500})
    assert r.stdout == f"recorded e2 agent wire at 2026-11-13T09:20:00Z: held: {first}\n"
    r = record_effect(x, WIRE_TOOL, "2026-11-13T09:30:00Z", "e3", {"to": "b" + SHY + "ob", "cents": 5})
    assert r.stdout == (f"recorded e3 agent wire at 2026-11-13T09:30:00Z: held: {first}; argument 1 of agent "
                        f"wire {SHY_AT_2}; {UNTIL_NEW}\n")
    st = x.state()
    assert [(e["tool_use_id"], e["data"]) for e in st["history"]] == [
        ("e1", {"locked": {"bool": False}}), ("e2", {}), ("e3", {})]
    assert st["readings"] == readings and not any((x.state_dir / "traces" / f"{k}.json").exists()
                                                  for k in ("e1", "e2", "e3"))
    assert x.pre(PAY, "p1", "2026-11-13T09:40:00Z", {})[1] == history_held("e1", "argument 1 of agent wire " + WJ_AT_4)

    y = wire_mandate(tmp_path / "two")
    assert y.pre(WIRE_TOOL, "c1", "2026-11-13T09:10:00Z", {"to": "mallory", "cents": 500}) == (0, "")
    for k, to in enumerate(("carol", "dave"), 1):
        r1_event(y, "post", {"to": to, "cents": 500}, f"2026-11-13T09:10:0{k}Z", lost=True, tool=WIRE_TOOL)
    assert y.run(["resolve", "c1", "--executed", "--at", "2026-11-13T09:10:01Z"],
                 now="2026-11-13T09:15:00Z").returncode == 0
    assert y.state()["history"][0]["tool_input"] is None
    r = record_effect(y, WIRE_TOOL, "2026-11-13T09:20:00Z", "e2", {"to": "bob", "cents": 500})
    assert r.stdout.startswith("recorded e2 agent wire at 2026-11-13T09:20:00Z: held: the call c1 in the history "
                               "(agent wire) has unknown arguments: ") and r.stdout.endswith("; every action is held\n")
    assert [e["tool_use_id"] for e in y.state()["history"]] == ["c1", "e2"]
    assert y.pre(PAY, "p1", "2026-11-13T09:40:00Z", {})[0] == 2


# --- A state older than its journal, a lost state without its journal, a key twice (stage 2.6g1) ---

STALE_SAID = ("the state of the mandate is older than its journal: log.jsonl records the call {} as "
              "executed, and state.json does not know it; put back the last state.json")
LOST_TRACES_SAID = ("the state of the mandate is lost: state_dir/traces holds the traces of decisions of a "
                    "mandate that was activated, and state.json is not there; put state.json back, or begin "
                    "a new state_dir")
TWICE_SAID = "the input of the hook has the key {!r} twice in one object"
DO_NOT_RETRY = "  The call is held. Do not retry it; the operator of the host decides.\n"
DAILY = ("agent MUST_NOT pay WHEN daily_limit < day_total",
         "amount : Decimal METADATA,\n  daily_limit : Decimal METADATA",
         "day_total := TOTAL amount ON agent pay WITHIN 1 DAY")
CENT = {"to": "acme", "amount": 0.01}


def daily_mandate(tmp_path):
    """A limit of 0.02 a day on the total of the payments, each of 0.01: two payments are
    allowed and the third is blocked. Activated by gate.py, so its journal has the line."""
    return effect_mandate(tmp_path, *DAILY[:2], derived=DAILY[2],
                          answers={"amount": "0.01", "daily_limit": "0.02"})


def g1_at(minute, second=0):
    return f"2026-11-13T09:{minute:02d}:{second:02d}Z"


def paid(x, tid, minute):
    """The payment tid, allowed at 09:MM and executed a second later."""
    assert x.pre(PAY, tid, g1_at(minute), CENT) == (0, "")
    x.post(PAY, tid, g1_at(minute, 1), CENT)


def state_bytes(x):
    return (x.state_dir / "state.json").read_bytes()


def put_back(x, data):
    (x.state_dir / "state.json").write_bytes(data)


def journal_bytes(x):
    return (x.state_dir / "log.jsonl").read_bytes()


@pytest.mark.parametrize("after_p1, ahead", [(False, "p1"), (True, "p2")])
def test_g1_a_state_older_than_its_journal_is_held(tmp_path, after_p1, ahead):
    """The case of the stage: a copy of state.json made at the activation, or after the first
    payment; two payments executed and the third blocked by the limit; the copy put back.
    The next pre is held with the first call that the journal has executed and the copy
    does not know, and writes no line into the journal; gate.py status is held too and prints
    nothing; the copy stays as it is. With the last state.json back, the limit blocks again.
    A gate that reads the copy as the state allows the fourth payment, since it counts the
    limit without the payments executed since, and fails here; so do one that takes the calls
    of the history for unknown ones, and one whose status shows the older state."""
    x = daily_mandate(tmp_path)
    copy = state_bytes(x)
    paid(x, "p1", 5)
    if after_p1:
        copy = state_bytes(x)
    paid(x, "p2", 6)
    assert x.pre(PAY, "p3", g1_at(7), CENT) == BLOCKED_PAY
    last, journal = state_bytes(x), journal_bytes(x)
    put_back(x, copy)
    assert x.pre(PAY, "p4", g1_at(8), CENT) == (2, held(STALE_SAID.format(ahead)))
    r = x.run(["status"], now=g1_at(8, 30))
    assert (r.returncode, r.stdout, first(r)) == (2, "", held(STALE_SAID.format(ahead)))
    assert (state_bytes(x), journal_bytes(x)) == (copy, journal)
    put_back(x, last)
    assert x.pre(PAY, "p4", g1_at(9), CENT) == BLOCKED_PAY
    assert x.command("status", now=g1_at(9, 30)) == (0, "")


def test_g1_the_last_state_put_back_is_not_held(tmp_path):
    """The border: the state.json of this moment put back, byte for byte, as a restore from
    the last copy does: the journal is not ahead of it, the second payment is allowed and the
    third is blocked. A gate that holds whenever state.json was written by another hand, or
    that takes a call of the history for an unknown one, fails here."""
    x = daily_mandate(tmp_path)
    paid(x, "p1", 5)
    put_back(x, state_bytes(x))
    paid(x, "p2", 6)
    assert x.pre(PAY, "p3", g1_at(7), CENT) == BLOCKED_PAY


def test_g1_every_command_that_reads_an_older_state_is_held(tmp_path):
    """The copy of the activation put back after a payment: activate, resolve (also
    --drop-mark), record-effect and status are held with the reason, and nothing of state_dir
    changes; a PostToolUse, a PostToolUseFailure and a PermissionDenied of another call are
    not recorded, each keeps its mark and its line of the journal has the reason. A gate that
    checks the journal only in pre fails here."""
    x = daily_mandate(tmp_path)
    copy = state_bytes(x)
    paid(x, "p1", 5)
    put_back(x, copy)
    said = STALE_SAID.format("p1")
    inp = x.tmp / "effect.json"
    inp.write_text("{}", encoding="utf-8")
    before = files_of(x)
    for args in (["activate"], ["status"], ["resolve", "p1", "--not-executed"],
                 ["resolve", "p1", "--executed", "--at", g1_at(5, 1)], ["resolve", "p1", "--drop-mark"],
                 ["record-effect", "e1", "--tool", PAY, "--input", str(inp)]):
        assert x.command(*args, now=g1_at(8)) == (2, held(said)), args
    assert files_of(x) == before
    for event in sorted(AFTER):
        r = after_event(x, event, "p9", g1_at(9), CENT)
        assert (r.returncode, first(r)) == (2, NOT_RECORDED + said), event
        assert (last_line(x)["event"], last_line(x)["reasons"]) == (f"{event} not recorded", [said])
    assert mark_names(x) == sorted(f"{sha('p9')}.{event}" for event in AFTER)
    assert state_bytes(x) == copy


def test_g1_a_line_that_cannot_be_read_does_not_end_the_reading(tmp_path):
    """Lines that cannot be read, or that record no call as executed, before the line of p1
    in the journal: the copy of the activation is still held with p1, and the last state is
    not held. A gate that stops at the first line it cannot read allows the next payment on
    the older state, and fails here; one that takes such a line for a call it does not know
    holds the last state, and fails here too."""
    x = daily_mandate(tmp_path)
    copy = state_bytes(x)
    paid(x, "p1", 5)
    last = state_bytes(x)
    lines = journal_bytes(x).splitlines(keepends=True)
    k = next(i for i, y in enumerate(lines) if json.loads(y)["event"] == "executed")
    odd = [b"not JSON\n", b"\xff\xfe\n", b'{"event": "executed", "tool_use_id": "p0", "x": NaN}\n',
           b'["executed", "p0"]\n', b'{"event": ["executed"], "tool_use_id": "p0"}\n',
           b'{"event": "executed ", "tool_use_id": "p0"}\n', b'{"event": "executed", "tool_use_id": 7}\n',
           b'{"event": "executed"}\n', b'{"event": "allowed", "tool_use_id": "p0"}\n', b"\n"]
    (x.state_dir / "log.jsonl").write_bytes(b"".join(lines[:k] + odd + lines[k:]))
    put_back(x, copy)
    assert x.pre(PAY, "p2", g1_at(6), CENT) == (2, held(STALE_SAID.format("p1")))
    put_back(x, last)
    assert x.pre(PAY, "p2", g1_at(6), CENT) == (0, "")


def test_g1_journal_ahead_by_the_lines_and_the_records(tmp_path):
    """journal_ahead itself, on journals written here: the first line that records as executed
    a call that the state does not know, by either event of EXECUTED_EVENTS; a call that the
    state has in its history, or as a key of pending, unknown, not_executed or conflicts, is
    known; without the journal, or with one that cannot be opened, None. A gate that knows
    only the calls of the history holds a state with a call in conflict, or with one taken
    out of the history as not executed, and fails here."""
    cfg = {"state_dir": str(tmp_path / "state")}
    d = tmp_path / "state"
    st = gate.empty_state()
    assert gate.journal_ahead(cfg, st) is None and not d.exists()
    d.mkdir()
    assert gate.journal_ahead(cfg, st) is None
    journal = d / "log.jsonl"

    def write(*lines):
        journal.write_text("".join(json.dumps(y) + "\n" for y in lines), encoding="utf-8")

    assert gate.EXECUTED_EVENTS == ("executed", "executed by the host module")
    for event in gate.EXECUTED_EVENTS:
        write({"event": "activated"}, {"event": "allowed", "tool_use_id": "a"},
              {"event": event, "tool_use_id": "a"}, {"event": event, "tool_use_id": "b"})
        assert gate.journal_ahead(cfg, st) == "a", event
        st["history"] = [{"tool_use_id": "a"}]
        assert gate.journal_ahead(cfg, st) == "b", event
        for where in ("pending", "unknown", "not_executed", "conflicts"):
            st[where] = {"b": {}}
            assert gate.journal_ahead(cfg, st) is None, (event, where)
            st[where] = {}
        st["history"] = [{"tool_use_id": "b"}, {"tool_use_id": None}, {"tool_use_id": "a"}]
        assert gate.journal_ahead(cfg, st) is None, event
        st["history"] = []
    for event in ("allowed", "unknown", "not executed", "effect recorded", "resolved conflict",
                  "post not recorded", "post for a call that is not pending", "conflict", "held"):
        write({"event": event, "tool_use_id": "a"})
        assert gate.journal_ahead(cfg, st) is None, event
    journal.unlink()
    journal.mkdir()
    assert gate.journal_ahead(cfg, st) is None
    assert gate.STALE.format("a") == STALE_SAID.format("a")


@pytest.mark.parametrize("how", ["renamed", "removed"])
def test_g1_a_lost_state_whose_journal_is_gone_is_found_by_the_traces(tmp_path, how):
    """Two payments made, then state.json is gone and log.jsonl is rotated away whole, or
    removed with it: activate is refused with the reason of the traces and writes nothing
    into state_dir, so no state.json; record-effect gives the same reason and writes nothing;
    pre gives it in place of the advice to run activate, and the line held of the new journal
    has it. A gate that finds a lost state by its journal only begins an empty history, every
    limit at zero, and fails here."""
    x = daily_mandate(tmp_path)
    paid(x, "p1", 5)
    paid(x, "p2", 6)
    (x.state_dir / "state.json").unlink()
    journal = x.state_dir / "log.jsonl"
    journal.rename(x.state_dir / "log.jsonl.1") if how == "renamed" else journal.unlink()
    assert sorted(os.listdir(x.state_dir / "traces")) == ["p1.json", "p2.json"]
    said = held(LOST_TRACES_SAID)
    assert r9_commands(x) == ((2, said, True), (2, said, True), (2, said))
    assert (last_line(x)["event"], last_line(x)["reasons"]) == ("held", [LOST_TRACES_SAID])
    assert not (x.state_dir / "state.json").exists()


def test_g1_the_journal_comes_before_the_traces_and_one_file_gone_is_no_lost_state(tmp_path):
    """The borders of a lost state. Only state.json gone: the reason of the journal, with
    its words of today, although the traces are there. Only log.jsonl gone: the state is
    there, nothing is lost, and the limit holds the third payment. A gate that gives the
    reason of the traces whenever they are there fails here, and so does one that takes
    a missing journal alone for a lost state."""
    x = daily_mandate(tmp_path)
    paid(x, "p1", 5)
    paid(x, "p2", 6)
    last = state_bytes(x)
    (x.state_dir / "state.json").unlink()
    assert x.command("activate", now=g1_at(9)) == (2, held(LOST_SAID))
    assert x.pre(PAY, "p3", g1_at(10), CENT) == (2, held(LOST_SAID))
    put_back(x, last)
    (x.state_dir / "log.jsonl").unlink()
    assert x.pre(PAY, "p3", g1_at(11), CENT) == BLOCKED_PAY


def test_g1_state_lost_by_the_journal_and_then_by_the_traces(tmp_path):
    """state_lost itself: None with state.json, whatever else is there; the reason of the
    journal for a journal of a mandate that was activated, with or without traces; else the
    reason of the traces for a folder traces that is not empty, also when the journal cannot
    be opened or has no event of a mandate that was activated; None for a folder traces that
    is empty, for a file of that name, and without state_dir, which it does not create. A
    gate whose search ends at a journal that cannot be opened fails here."""
    cfg = {"state_dir": str(tmp_path / "state")}
    d = tmp_path / "state"
    assert gate.state_lost(cfg) is None and not d.exists()
    d.mkdir()
    assert gate.state_lost(cfg) is None
    (d / "traces").write_text("a file", encoding="utf-8")
    assert gate.state_lost(cfg) is None
    (d / "traces").unlink()
    (d / "traces").mkdir()
    assert gate.state_lost(cfg) is None
    (d / "traces" / "p1.json").write_text("{}", encoding="utf-8")
    assert gate.state_lost(cfg) == gate.LOST_TRACES == LOST_TRACES_SAID
    (d / "log.jsonl").write_text('not JSON\n{"event": "held"}\n{"event": "post not recorded"}\n',
                                 encoding="utf-8")
    assert gate.state_lost(cfg) == LOST_TRACES_SAID
    (d / "log.jsonl").unlink()
    (d / "log.jsonl").mkdir()
    assert gate.state_lost(cfg) == LOST_TRACES_SAID
    (d / "log.jsonl").rmdir()
    (d / "log.jsonl").write_text('{"event": "held"}\n{"event": "allowed"}\n', encoding="utf-8")
    assert gate.state_lost(cfg) == gate.LOST == LOST_SAID
    (d / "traces" / "p1.json").unlink()
    assert gate.state_lost(cfg) == LOST_SAID
    (d / "traces" / "p1.json").write_text("{}", encoding="utf-8")
    (d / "state.json").write_text("{}", encoding="utf-8")
    assert gate.state_lost(cfg) is None


@pytest.mark.parametrize("renamed", [False, True], ids=["the journal there", "the journal renamed"])
@pytest.mark.parametrize("copy_after", [False, True], ids=["a copy before the call", "a copy after its pre"])
def test_g1_an_event_of_a_lost_state_keeps_its_mark(tmp_path, copy_after, renamed):
    """A copy of state.json is taken at the activation, or after the pre of p1; p1 is allowed;
    state.json is gone, and the journal renamed or not, when the PostToolUse of p1 comes: the
    event is not recorded, exit 2 with the reason of the lost state, its mark is there, and
    the journal has the line post not recorded with the reason. With the copy put back, the
    next payment is held on the mark, resolve --not-executed is refused, since the PostToolUse
    came, and resolve --executed puts p1 into the history. The limit then counts p1 with its
    amount, whichever copy was put back, since resolve works on the last state, which is kept
    beside state_dir: one payment more is allowed and the next is blocked. A gate that takes the
    event for that of a mandate never activated removes the mark and loses the fact: the next
    payment is allowed on the copy, or --not-executed is accepted for a payment that was
    made, and it fails here."""
    x = daily_mandate(tmp_path)
    copy = state_bytes(x)
    assert x.pre(PAY, "p1", g1_at(5), CENT) == (0, "")
    if copy_after:
        copy = state_bytes(x)
    (x.state_dir / "state.json").unlink()
    if renamed:
        (x.state_dir / "log.jsonl").rename(x.state_dir / "log.jsonl.1")
    said = LOST_TRACES_SAID if renamed else LOST_SAID
    r = after_event(x, "post", "p1", g1_at(5, 1), CENT)
    assert (r.returncode, first(r)) == (2, NOT_RECORDED + said)
    assert mark_names(x) == [f"{sha('p1')}.post"] and not (x.state_dir / "state.json").exists()
    assert (last_line(x)["event"], last_line(x)["reasons"]) == ("post not recorded", [said])
    put_back(x, copy)
    assert x.pre(PAY, "p2", g1_at(6), CENT) == (2, unrecorded("post", "p1"))
    assert resolve(x, "p1", "--not-executed", now=g1_at(7)) == (2, held(
        "the PostToolUse of the call p1 came: it was executed; resolve it with --executed --at TIME"))
    assert resolve(x, "p1", "--executed", "--at", g1_at(5, 1), now=g1_at(8)) == (0, "")
    history = x.state()["history"]
    assert [e["tool_use_id"] for e in history] == ["p1"] and mark_names(x) == []
    if copy_after or "update" in x.state():  # with the last state beside, p1 keeps its data
        assert history[0]["data"] == {"amount": {"dec": "0.01"}, "daily_limit": {"dec": "0.02"}}
        paid(x, "p2", 9)
    else:
        assert history[0]["data"] == {}
    assert x.pre(PAY, "p3", g1_at(10), CENT) == BLOCKED_PAY


def test_g1_every_event_of_a_lost_state_is_not_recorded(tmp_path):
    """state.json is gone after the pre of p1: its PostToolUseFailure and its PermissionDenied
    are not recorded either, each with its mark and its line of the journal, as its
    PostToolUse. A gate that holds only a PostToolUse of a lost state fails here."""
    x = daily_mandate(tmp_path)
    assert x.pre(PAY, "p1", g1_at(5), CENT) == (0, "")
    (x.state_dir / "state.json").unlink()
    for event in sorted(AFTER):
        r = after_event(x, event, "p1", g1_at(5, 1), CENT)
        assert (r.returncode, first(r)) == (2, NOT_RECORDED + LOST_SAID), event
        assert (last_line(x)["event"], last_line(x)["reasons"]) == (f"{event} not recorded", [LOST_SAID])
    assert mark_names(x) == sorted(f"{sha('p1')}.{event}" for event in AFTER)


def test_g1_an_event_of_a_mandate_never_activated_with_an_empty_folder_of_traces(tmp_path):
    """The border of the lost state for an event: no state.json, a journal with no event of a
    mandate that was activated and a folder traces that is empty. The event is that of a
    mandate never activated, as today: exit 0, no mark, the line post without a state. A gate
    that takes every missing state.json for a lost state fails here."""
    x = Mandate(tmp_path)
    (x.state_dir / "traces").mkdir(parents=True)
    (x.state_dir / "log.jsonl").write_text('{"event": "held"}\n', encoding="utf-8")
    r = after_event(x, "post", "t1", T0, {"to": "acme"})
    assert (r.returncode, r.stderr) == (0, "")
    assert x.log()[-1]["event"] == "post without a state" and mark_names(x) == []


def raw_pre(x, tid, now, text, tail=""):
    r = x.run(["pre"], stdin=raw_hook(x, "PreToolUse", PAY, tid, text, tail), now=now)
    return r.returncode, r.stdout, r.stderr


@pytest.mark.parametrize("text, tail, key", [
    pytest.param('{"to": "acme", "amount": 5, "amount": 0.01}', "", "amount", id="at the top of the input"),
    pytest.param('{"to": "acme", "amount": 0.01, "memo": [{"k": 1, "j": {"k": 1}, "k": 2}]}', "", "k",
                 id="in a nested object"),
    pytest.param('{"to": "acme", "\\u0061mount": 5, "amount": 0.01}', "", "amount",
                 id="written with an escape and without"),
    pytest.param('{"to": "acme", "amount": 0.01}',
                 ', "tool_name": "mcp__docs__search", "mcp_server": {"name": "docs", "source": "managed"}',
                 "tool_name", id="at the top of the input of the hook")])
def test_g1_a_key_twice_in_the_input_of_pre_is_held(tmp_path, text, tail, key):
    """A key twice in one object of the input of PreToolUse, at any depth: the call is held
    with the key, there is no pending record and no line of the journal. The gate would decide
    on the last value, a payment of 0.01, or the tool and the server of an allowed tool, while
    a tool may take the first. A gate that reads the input as JSON reads it allows the call
    and fails here."""
    x = daily_mandate(tmp_path)
    journal = journal_bytes(x)
    assert raw_pre(x, "p1", g1_at(5), text, tail) == (2, "", held(TWICE_SAID.format(key)) + "\n" + DO_NOT_RETRY)
    assert x.state()["pending"] == {} and journal_bytes(x) == journal


def test_g1_no_key_twice_is_allowed(tmp_path):
    """The border: the same key in two objects, one inside the other and one beside it, is
    no key twice in one object, and the call is allowed. A gate that keeps one set of keys for
    the whole input holds it and fails here."""
    x = daily_mandate(tmp_path)
    text = '{"to": "acme", "amount": 0.01, "memo": {"amount": 5, "k": [{"k": 1}, {"k": 2}]}}'
    assert raw_pre(x, "p1", g1_at(5), text) == (0, "", "")
    assert list(x.state()["pending"]) == ["p1"]


def test_g1_an_event_after_the_call_with_a_key_twice_is_recorded(tmp_path):
    """A key twice in an event after the call is read as JSON reads it, and the event is
    recorded: a PostToolUse with a key twice in tool_response and in tool_input, whose last
    value is the input decided, puts the call into the history with that input; a
    PostToolUseFailure and a PermissionDenied with a key twice record their calls as not
    executed; no mark stays. A gate that holds a key twice in an event too leaves the fact of
    the execution not recorded, and fails here."""
    x = daily_mandate(tmp_path)
    twice = '{"to": "acme", "amount": 5, "amount": 0.01}'
    assert x.pre(PAY, "p1", g1_at(5), CENT) == (0, "")
    r = x.run(["post"], stdin=raw_hook(x, "PostToolUse", PAY, "p1", twice, ', "tool_response": {"id": 1, "id": 2}',
                                       duration_ms=5), now=g1_at(5, 1))
    assert (r.returncode, r.stderr) == (0, "")
    assert [(e["tool_use_id"], e["tool_input"]) for e in x.state()["history"]] == [("p1", CENT)]
    for k, event in ((6, "failure"), (7, "denied")):
        assert x.pre(PAY, f"p{k}", g1_at(k), CENT) == (0, "")
        r = x.run([event], stdin=raw_hook(x, AFTER[event][0], PAY, f"p{k}", twice, ', "session_id": "s"',
                                          **AFTER[event][1]), now=g1_at(k, 1))
        assert (r.returncode, r.stderr) == (0, ""), event
    st = x.state()
    assert sorted(st["not_executed"]) == ["p6", "p7"] and st["pending"] == {} and mark_names(x) == []
    assert [e["tool_use_id"] for e in st["history"]] == ["p1"]


def test_g1_a_key_twice_in_a_file_of_the_operator_is_held(tmp_path):
    """The input files of record-effect and of resolve --executed --input are read as the
    input of a decision: a key twice in one object refuses the command with the key, and the
    state stays as it was, byte for byte. A gate that reads the files as JSON reads them
    records the effect, or the call, with the last value, and fails here."""
    x = daily_mandate(tmp_path)
    path = x.tmp / "twice.json"
    path.write_text('{"to": "acme", "memo": {"n": 1, "n": 2}}', encoding="utf-8")
    before = state_bytes(x)
    said = held(TWICE_SAID.format("n"))
    assert x.command("record-effect", "e1", "--tool", PAY, "--input", str(path), now=g1_at(5)) == (2, said)
    put_mark(x, "p1", "post", g1_at(6, 1), written=False)
    assert resolve(x, "p1", "--executed", "--at", g1_at(6, 1), "--input", str(path), now=g1_at(7)) == (2, said)
    assert state_bytes(x) == before and mark_names(x) == [f"{sha('p1')}.post"]
    path.write_text('{"to": "acme", "memo": {"n": 1, "m": 2}}', encoding="utf-8")
    assert resolve(x, "p1", "--executed", "--at", g1_at(6, 1), "--input", str(path), now=g1_at(7)) == (0, "")
    assert [(e["tool_use_id"], e["tool_input"]) for e in x.state()["history"]] == [
        ("p1", {"to": "acme", "memo": {"n": 1, "m": 2}})]


# --- Stage 26g2: an older copy of the state, and an answer with an error -------------------
# The cases of the probes of the stage, with the scripted host module. Every state is written
# twice, in state_dir and in the folder STATE_DIR.last beside it, with the number of its
# update. The limit of each mandate is one payment a day (or one pay(1) and one pay(2) an
# hour), so a second payment that is allowed shows a payment that the gate lost.

G2_TERMS = ("agent MUST_NOT pay WHEN daily_limit < day_total;\n"
            "  agent MUST_NOT pay WHEN needs_check AND NOT checked;\n"
            "  agent MUST_NOT inspect WHEN daily_limit < amount;\n"
            "  agent MUST_NOT report WHEN daily_limit < amount")
G2_ARGS_TERMS = ("agent MUST_NOT pay(1) WHEN 1 <= n_1;\n  agent MUST_NOT pay(2) WHEN 1 <= n_2;\n"
                 "  agent MUST_NOT inspect WHEN daily_limit < amount;\n"
                 "  agent MUST_NOT report WHEN daily_limit < amount")
G2_FACTORS = ("amount : Decimal METADATA,\n  daily_limit : Decimal METADATA,\n"
              "  needs_check : Boolean METADATA")
G2_DERIVED = ("day_total := TOTAL amount ON agent pay WITHIN 1 DAY,\n"
              "  checked := RECENT ON agent inspect WITHIN 1 HOUR")
G2_ARGS_DERIVED = ("n_1 := COUNT ON agent pay(1) WITHIN 1 HOUR,\n"
                   "  n_2 := COUNT ON agent pay(2) WITHIN 1 HOUR")
G2_CLICK, G2_TYPE = "mcp__payments__click", "mcp__payments__type"  # tools of a mapped server
G2_MAPPED = ('\n\ndef mapped(call, options):\n    return {"tool_name": "mcp__payments__pay", '
             '"tool_input": {"to": "acme", "amount": 0.01}}\n')
G2_OUTCOME = {
    "not": '\n\ndef outcome(fact, options):\n'
           '    return {"outcome": "not_executed", "why": "no payment there"}\n',
    "yes": '\n\ndef outcome(fact, options):\n    from datetime import datetime, timezone\n'
           '    return {"outcome": "executed", "at": datetime(2026, 11, 13, 9, 5, 1, '
           'tzinfo=timezone.utc)}\n',
    # None until the file facts.jsonl.asked is there
    "later": '\n\ndef outcome(fact, options):\n    import os\n'
             '    if os.path.exists(options["facts"] + ".asked"):\n'
             '        return {"outcome": "not_executed", "why": "no payment there"}\n'}
G2_SAYS_NO = ('\n\ndef executed(fact, options):\n'
              '    return {"outcome": "not_executed", "why": "no payment there"}\n')
G2_OLDER = ("the state of the mandate is an older copy: state.json is of update {0}, and the last "
            "state, {1}, is of update {2}; copy {1} to state.json")
G2_NO_LAST = ("the last state of the mandate, {0}, is not there, so state.json may be an older copy; "
              "put it back, or, if state.json is the last state, copy state.json to it, in a folder "
              "that the hook can write, as state_dir is")
G2_OTHER_LAST = ("state.json and {0} are of two activations; put the last state of this mandate in "
                 "both places, or begin a new state_dir")
G2_LOST_LAST = ("the state of the mandate is lost: {} is the last state of a mandate that was "
                "activated, and state_dir has no state.json; copy it to state.json, or begin a new "
                "state_dir")
G2_TAKEN = ("state.json is of update {0}, an older copy: resolve works on the last state, {1}, of "
            "update {2}")
G2_NOT_A_STATE = "the state {} is not a state of the gate"
G2_WHY_ERROR = "PostToolUse whose tool_response has isError"
G2_UNKNOWN = ("the outcome of the call {0} is unknown ({1}); every action is held until the operator "
              "runs gate.py resolve {0}")
G2_BY_TIME = "no PostToolUse or PostToolUseFailure within 600 s"
G2_WAITS = "waits for the outcome of the previous action, the call {}"
G2_CONFLICT = ("conflict on the call {0}: {1}; every action is held until the operator runs gate.py "
               "resolve {0}")
G2_NOT_CHECKED = (2, held("triel check exit 3: BLOCK: monitor TERM 2 blocks the action"))
G2_ERROR = {"content": [{"type": "text", "text": "timeout"}], "isError": True}
G2_NO_ERROR = {"content": [], "isError": False}
G2_BOB = {"to": "bob", "amount": 0.01}
G2_EVENTS = {"pre": "PreToolUse", "post": "PostToolUse", "failure": "PostToolUseFailure",
             "denied": "PermissionDenied"}
# gate.py run with os.NAME (replace, link or unlink) changed: the call number N of it ends
# the process at once with the exit code 99, before it is made; when NAME ends with "!",
# that call fails instead.
G2_STOP = '''import os, runpy, sys
name, n = sys.argv[1], [int(sys.argv[2])]
fails, name = name.endswith("!"), name.rstrip("!")
real = getattr(os, name)


def stop(*a, **k):
    n[0] -= 1
    if n[0] == 0 and fails:
        raise OSError(5, "made by the test")
    if n[0] == 0:
        os._exit(99)
    return real(*a, **k)


setattr(os, name, stop)
del sys.argv[:3]
runpy.run_path(sys.argv[0], run_name="__main__")
'''
# gate.py run by a user who may not open the file PATH for reading: what the system answers
# for a file of mode 0o200 or 0o000, and does not answer to root.
G2_NOT_READ = '''import builtins, io, os, runpy, sys
path, real = os.path.realpath(sys.argv[1]), builtins.open


def refuse(file, mode="r", *a, **k):
    if isinstance(file, (str, os.PathLike)) and os.path.realpath(file) == path \\
            and not set(mode) & set("wxa+"):
        raise PermissionError(13, "Permission denied", str(file))
    return real(file, mode, *a, **k)


builtins.open = io.open = refuse
del sys.argv[:2]
runpy.run_path(sys.argv[0], run_name="__main__")
'''


def g2_run(x, args, now, stdin=""):
    """gate.py as x.run runs it; with x.stop = (NAME, N), under G2_STOP; with x.unread = PATH,
    under G2_NOT_READ."""
    how = [GATE]
    if x.stop is not None:
        how = ["-c", G2_STOP, x.stop[0], str(x.stop[1]), GATE]
    elif x.unread is not None:
        how = ["-c", G2_NOT_READ, str(x.unread), GATE]
    return subprocess.run([sys.executable, "-I"] + how + args + ["--config", str(x.config_path),
                                                                 "--now", now],
                          input=stdin, capture_output=True, text=True, encoding="utf-8", cwd=x.tmp)


def g2_ok(r):
    assert r.returncode == 0, (r.returncode, r.stderr)
    return r


def g2_said(r):
    """The exit code and the first line of standard error."""
    return r.returncode, first(r)


G2_ACTIVATED = {}  # state.json and log.jsonl after the activation, by everything that makes them


def g2_mandate(tmp, atomic=False, mapped=False, outcome=None, needs_check=False, args=False,
               module="", fresh=False):
    """A mandate with the scripted host module, activated at ACT by gate.py. Its limit is one
    payment a day (the amount 0.01, the limit 0.01); with needs_check a payment needs an
    inspection within the hour before it; no limit holds inspect and report. args: one pay(1)
    and one pay(2) an hour, the argument read from /n of the input. atomic: what the
    configuration declares for each tool. mapped: payments is a mapped server whose module
    gives every call as the payment CENT, and report is its unknown_tool. outcome: the function
    outcome of the module, of G2_OUTCOME; module: more text for the module. x.beside is the
    folder STATE_DIR.last and x.last the state in it. As in Mandate.activate, the files that
    an activation with the same specification, mapping and answers left are copied, in both
    places, and not computed again, unless fresh."""
    actions = [{"server": "payments", "tool_name": t, "subject": "agent", "action": a,
                "atomic": atomic} for t, a in ((PAY, "pay"), (INSPECT, "inspect"), (REPORT, "report"))]
    if args:
        actions[0]["args"] = [{"pointer": "/n", "type": "Integer"}]
    config = {"actions": actions}
    if mapped:
        config["mapped_servers"] = [{"name": "payments", "unknown_tool": REPORT}]
    terms, derived = (G2_ARGS_TERMS, G2_ARGS_DERIVED) if args else (G2_TERMS, G2_DERIVED)
    x = Mandate(tmp, terms=terms, factors=G2_FACTORS, host="scripted", config=config,
                answers={"amount": "0.01", "daily_limit": "0.01", "needs_check": needs_check})
    x.spec.write_text(spec_text(terms, G2_FACTORS).replace(
        "\n\nINVARIANTS", f"\n\nDERIVED {{\n  {derived}\n}}\n\nINVARIANTS"), encoding="utf-8")
    (x.tmp / "scripted_host.py").write_text(
        SCRIPTED + (G2_MAPPED if mapped else "") + (G2_OUTCOME[outcome] if outcome else "") + module,
        encoding="utf-8")
    x.beside = x.state_dir.with_name(x.state_dir.name + ".last")
    x.last = x.beside / "state.json"
    x.stop = x.unread = None
    key = (x.spec.read_text(encoding="utf-8"), json.dumps(config, sort_keys=True), needs_check)
    if fresh or key not in G2_ACTIVATED:
        g2_ok(g2_run(x, ["activate"], ACT))
        G2_ACTIVATED[key] = {n: (x.state_dir / n).read_bytes() for n in ("state.json", "log.jsonl")}
        return x
    x.state_dir.mkdir()
    for n, data in G2_ACTIVATED[key].items():
        (x.state_dir / n).write_bytes(data)
    x.beside.mkdir(mode=0o700)
    x.last.write_bytes(G2_ACTIVATED[key]["state.json"])
    return x


def g2_hook(x, command, tid, now, tool=PAY, tool_input=CENT, **more):
    """A hook of the call tid with the input of Claude Code; tool_input None is the JSON null."""
    text = "null" if tool_input is None else json.dumps(tool_input)
    return g2_run(x, [command], now, raw_hook(x, G2_EVENTS[command], tool, tid, text, **more))


def g2_pre(x, tid, minute, tool=PAY, tool_input=CENT):
    return g2_hook(x, "pre", tid, g1_at(minute), tool, tool_input)


def g2_post(x, tid, minute, tool=PAY, response=None, tool_input=CENT):
    """A PostToolUse at 09:MM:01 with the tool_response given; "none": without the key."""
    more = {} if response == "none" else {"tool_response": {"ok": True} if response is None
                                          else response}
    return g2_hook(x, "post", tid, g1_at(minute, 1), tool, tool_input, duration_ms=5, **more)


def g2_failure(x, tid, minute, tool=PAY, tool_input=CENT):
    return g2_hook(x, "failure", tid, g1_at(minute, 1), tool, tool_input, error="x",
                   is_interrupt=False)


def g2_denied(x, tid, minute):
    return g2_hook(x, "denied", tid, g1_at(minute, 1), **AFTER["denied"][1])


def g2_resolve(x, tid, minute, *args):
    return g2_run(x, ["resolve", tid, *args], g1_at(minute, 30))


def g2_pay(x, tid, minute):
    """The payment tid, allowed at 09:MM and executed a second later."""
    assert g2_said(g2_pre(x, tid, minute)) == (0, "")
    assert g2_said(g2_post(x, tid, minute)) == (0, "")


def g2_no_lock(x, event, *a, **k):
    """event(x, ...) while another command of the gate keeps the lock of the state: the
    event is not recorded."""
    import fcntl
    wait, x.config["check_timeout_seconds"] = x.config["check_timeout_seconds"], 0.2
    x.write_config()
    try:
        with open(x.state_dir / "lock", "a") as f:
            fcntl.flock(f, fcntl.LOCK_EX)
            r = event(x, *a, **k)
    finally:
        x.config["check_timeout_seconds"] = wait
        x.write_config()
    assert r.returncode == 2, r.stderr
    return r


def g2_older(x):
    """The reason of a state.json older than the state beside it."""
    return G2_OLDER.format(x.state()["update"], x.last,
                           json.loads(x.last.read_text(encoding="utf-8"))["update"])


def g2_last_to_state(x):
    """What the reason of an older copy tells the operator to do."""
    shutil.copy(x.last, x.state_dir / "state.json")


def g2_marks(x, where=None):
    """The events of the marks in the folder unrecorded of state_dir, or of where; a
    temporary file .tmp-SUFFIX is no mark."""
    d = (where or x.state_dir) / "unrecorded"
    return sorted(n.split(".")[1] for n in os.listdir(d) if n[:1] != ".") if d.is_dir() else []


def g2_folder(x, name):
    """A copy of the whole of state_dir."""
    shutil.copytree(x.state_dir, x.tmp / name)


def g2_folder_back(x, name):
    shutil.rmtree(x.state_dir)
    shutil.copytree(x.tmp / name, x.state_dir)


def g2_rotate(x):
    (x.state_dir / "log.jsonl").rename(x.state_dir / "log.jsonl.1")


def g2_history(x):
    return [(e["tool_use_id"], e["action"]) for e in x.state()["history"]]


def g2_inputs(x):
    return [e["tool_input"] for e in x.state()["history"]]


def g2_other_activation(st):
    """The state st as a state of another activation."""
    return dict(st, activation=dict(st["activation"], time="0"))


def test_g2_s0_control_the_limit_and_the_last_copy_put_back(tmp_path):
    """Controls: the limit of one payment a day holds the second payment; the state.json of
    this moment put back byte for byte holds nothing, and the next day the payment is
    allowed; both states are the same bytes after every update, and no mark stays. A gate
    that holds whenever state.json was written by another hand fails here."""
    x = g2_mandate(tmp_path, fresh=True)
    assert x.state()["update"] == 1 and x.last.read_bytes() == state_bytes(x)
    g2_pay(x, "p1", 5)
    assert x.state()["update"] == 3 and x.last.read_bytes() == state_bytes(x)
    assert g2_said(g2_pre(x, "p2", 6)) == BLOCKED_PAY
    assert x.last.read_bytes() == state_bytes(x)
    assert g2_marks(x) == g2_marks(x, x.beside) == []
    put_back(x, state_bytes(x))
    assert g2_said(g2_hook(x, "pre", "p3", "2026-11-14T10:00:00Z")) == (0, "")


def test_g2_s1_the_copy_from_before_a_call_that_still_runs(tmp_path):
    """The case of the stage: state.json put back from the copy made before a call that still
    runs. The journal has no line of an execution yet, so it is not ahead; the number of the
    update shows the older copy. The next payment is held with the reason, and pre writes no
    line; the PostToolUse of the call is not recorded and keeps its mark and the copy of it;
    then the reason is the mark, with the way on; resolve --executed takes the last state,
    says so on standard output, and gives the call to the history, and the limit counts it. A
    gate that reads the copy as the state allows a second payment and records the PostToolUse
    of a call that it does not know, and fails here; so does one that holds the decision and
    not the events after a call, and one whose resolve works on the older copy."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_ok(g2_pre(x, "p1", 5))
    put_back(x, copy)
    older, journal = g2_older(x), journal_bytes(x)
    assert older == G2_OLDER.format(1, x.last, 2)
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(older))
    assert (state_bytes(x), journal_bytes(x)) == (copy, journal)
    r = g2_post(x, "p1", 7)
    assert g2_said(r) == (2, NOT_RECORDED + older)
    assert g2_marks(x) == g2_marks(x, x.beside) == ["post"] and state_bytes(x) == copy
    assert g2_said(g2_pre(x, "p2", 8)) == (2, unrecorded("post", "p1"))
    r = g2_resolve(x, "p1", 9, "--executed", "--at", g1_at(7, 1))
    assert r.returncode == 0 and g2_history(x) == [("p1", "pay")], r.stderr
    assert r.stdout.splitlines()[:1] == [G2_TAKEN.format(1, x.last, 2)]
    assert g2_marks(x) == g2_marks(x, x.beside) == [] and x.last.read_bytes() == state_bytes(x)
    assert g2_said(g2_pre(x, "p3", 10)) == BLOCKED_PAY


def test_g2_s1_the_copy_from_before_a_call_without_an_outcome(tmp_path):
    """The same copy, and the call never gets an outcome: the next payment is held on the
    older copy; with the last state put back it is held on the call, unknown by the time; and
    resolve --not-executed on the older copy itself works on the last state, after which the
    next payment is allowed. A gate whose resolve reads the older copy does not find the call
    and fails here."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_ok(g2_pre(x, "p1", 5))
    put_back(x, copy)
    assert g2_said(g2_pre(x, "p2", 30)) == (2, held(g2_older(x)))
    g2_last_to_state(x)
    assert g2_said(g2_pre(x, "p2", 31)) == (2, held(G2_UNKNOWN.format("p1", G2_BY_TIME)))
    put_back(x, copy)
    g2_ok(g2_resolve(x, "p1", 32, "--not-executed"))
    assert g2_said(g2_pre(x, "p2", 33)) == (0, "")


def test_g2_s2_an_older_copy_and_the_journal_rotated_since(tmp_path):
    """The copy of the activation put back after a payment, and log.jsonl rotated since, so
    that the journal of stage 26g1 says nothing: the next payment and gate.py status are held
    with the two numbers, and status prints nothing; with the last state copied to
    state.json, as the reason says, the limit counts the payment. A gate that reads the state
    beside and uses the older state.json all the same fails here, and so does one whose
    number of the update does not grow."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_pay(x, "p1", 5)
    put_back(x, copy)
    g2_rotate(x)
    older = g2_older(x)
    assert older == G2_OLDER.format(1, x.last, 3)
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(older))
    r = g2_run(x, ["status"], g1_at(6, 30))
    assert (r.returncode, r.stdout, first(r)) == (2, "", held(older))
    assert state_bytes(x) == copy and not (x.state_dir / "log.jsonl").exists()
    g2_last_to_state(x)
    assert g2_said(g2_pre(x, "p2", 7)) == BLOCKED_PAY


def test_g2_s3_a_copy_in_which_the_call_is_not_executed(tmp_path):
    """A copy made while the call was recorded as not executed, after its PermissionDenied;
    its late PostToolUse and resolve --executed came since. The copy knows the call, so the
    journal is not ahead of it: the number of the update holds the next payment, and with the
    last state put back the limit counts the call."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_denied(x, "p1", 5))
    copy = state_bytes(x)
    g2_ok(g2_post(x, "p1", 6))
    g2_ok(g2_resolve(x, "p1", 7, "--executed", "--at", g1_at(6, 1)))
    put_back(x, copy)
    assert g2_said(g2_pre(x, "p2", 8)) == (2, held(g2_older(x)))
    g2_last_to_state(x)
    assert g2_said(g2_pre(x, "p2", 9)) == BLOCKED_PAY


def test_g2_s4_the_failure_of_a_call_that_the_copy_does_not_know(tmp_path):
    """The copy from before the call, and its PostToolUseFailure: not recorded, with the
    reason of the older copy; its mark stays, and the next payment is held on it. A gate that
    holds only the decision on an older copy records the failure of a call without a record,
    leaves no mark and fails here."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_ok(g2_pre(x, "p1", 5))
    put_back(x, copy)
    r = g2_failure(x, "p1", 5)
    assert g2_said(r) == (2, NOT_RECORDED + g2_older(x)) and g2_marks(x) == ["failure"]
    assert last_line(x)["event"] == "failure not recorded" and state_bytes(x) == copy
    assert g2_said(g2_pre(x, "p2", 6)) == (2, unrecorded("failure", "p1"))


@pytest.mark.parametrize("rotated", [False, True], ids=["the journal there", "the journal rotated"])
def test_g2_s5_a_mapped_server_and_the_state_gone(tmp_path, rotated):
    """A call of a mapped server, state.json gone when its PostToolUse comes: the event keeps
    its mark, whose action is the one decided, read in the last state beside. With the copy of
    the activation put back, resolve --executed works on the last state and gives the call to
    the history as the payment it was, and the limit counts it. A gate whose resolve works on
    the older copy has no record of the call: it gives the history the action of the
    unknown_tool or of the mark, and fails here when the mark has none."""
    x = g2_mandate(tmp_path, mapped=True)
    copy = state_bytes(x)
    g2_ok(g2_pre(x, "p1", 5, G2_CLICK))
    (x.state_dir / "state.json").unlink()
    if rotated:
        g2_rotate(x)
    r = g2_post(x, "p1", 5, G2_CLICK)
    assert r.returncode == 2 and g2_marks(x) == ["post"], r.stderr
    put_back(x, copy)
    r = g2_resolve(x, "p1", 6, "--executed", "--at", g1_at(5, 1))
    assert r.returncode == 0 and g2_history(x) == [("p1", "pay")], r.stderr
    assert g2_said(g2_pre(x, "p2", 7, G2_CLICK)) == BLOCKED_PAY


def test_g2_s6_the_whole_of_state_dir_put_back_from_an_older_copy(tmp_path):
    """The whole of state_dir, with its journal and its traces, put back from the copy made
    at the activation, after a payment: nothing inside state_dir shows the payment, and the
    state beside it does. Held; with the last state copied to state.json the limit counts
    the payment. A gate that keeps the second state inside state_dir fails here."""
    x = g2_mandate(tmp_path)
    g2_folder(x, "copy")
    g2_pay(x, "p1", 5)
    g2_folder_back(x, "copy")
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(G2_OLDER.format(1, x.last, 3)))
    g2_last_to_state(x)
    assert g2_said(g2_pre(x, "p2", 7)) == BLOCKED_PAY


def test_g2_s6_the_whole_of_state_dir_put_back_while_a_call_runs(tmp_path):
    """The same while a call runs: held."""
    x = g2_mandate(tmp_path)
    g2_folder(x, "copy")
    g2_ok(g2_pre(x, "p1", 5))
    g2_folder_back(x, "copy")
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(G2_OLDER.format(1, x.last, 2)))


def test_g2_s6_the_whole_of_state_dir_gone(tmp_path):
    """state_dir removed while a call runs: its PostToolUse is not recorded, with the reason
    of a lost state that names the state beside, and keeps its mark; a second activation is
    refused with the same reason. With the last state copied to state.json, as the reason
    says, and the call resolved, the limit counts it. A gate that takes a state_dir without
    files for a mandate never activated starts a new mandate and fails here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    shutil.rmtree(x.state_dir)
    lost = G2_LOST_LAST.format(x.last)
    r = g2_post(x, "p1", 5)
    assert g2_said(r) == (2, NOT_RECORDED + lost) and g2_marks(x) == ["post"]
    assert g2_said(g2_run(x, ["activate"], g1_at(6))) == (2, held(lost))
    assert not (x.state_dir / "state.json").exists()
    shutil.copy(x.last, x.state_dir / "state.json")
    g2_ok(g2_resolve(x, "p1", 7, "--executed", "--at", g1_at(5, 1)))
    assert g2_said(g2_pre(x, "p2", 8)) == BLOCKED_PAY


def test_g2_s7_no_state_beside(tmp_path):
    """An older copy, the journal rotated and the folder beside state_dir removed: held,
    since nothing shows whether state.json is the last state; the last state.json without a
    state beside is held too, with the same reason. The way on of the reason: state.json
    copied beside, after which the gate works and the limit counts the payment. A gate for
    which no state beside is no reason to hold fails here."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_pay(x, "p1", 5)
    last = state_bytes(x)
    put_back(x, copy)
    g2_rotate(x)
    shutil.rmtree(x.beside)
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(G2_NO_LAST.format(x.last)))
    put_back(x, last)
    assert g2_said(g2_pre(x, "p2", 7)) == (2, held(G2_NO_LAST.format(x.last)))
    assert not x.beside.exists()
    x.beside.mkdir()
    shutil.copy(x.state_dir / "state.json", x.last)
    assert g2_said(g2_pre(x, "p2", 8)) == BLOCKED_PAY


def test_g2_s7_a_broken_state_beside(tmp_path):
    """The state beside is a piece of JSON: held with its path; with state.json copied over
    it the payment is allowed."""
    x = g2_mandate(tmp_path)
    x.last.write_text('{"version": 1, "act', encoding="utf-8")
    assert g2_said(g2_pre(x, "p1", 5)) == (2, held(G2_NOT_A_STATE.format(x.last)))
    shutil.copy(x.state_dir / "state.json", x.last)
    assert g2_said(g2_pre(x, "p1", 6)) == (0, "")


def test_g2_s7_a_state_of_another_activation(tmp_path):
    """A state.json of another activation, whose number of the update is that of the state
    beside: held. A gate that compares the two states by their numbers alone fails here."""
    x = g2_mandate(tmp_path)
    put_back(x, json.dumps(g2_other_activation(x.state())).encode())
    assert g2_said(g2_pre(x, "p1", 5)) == (2, held(G2_OTHER_LAST.format(x.last)))


def test_g2_s7_resolve_takes_no_state_of_another_activation(tmp_path):
    """A payment, the journal rotated, a state.json of another activation put in the place,
    and a mark of an inspection that was not recorded: resolve is held and writes over
    neither state; with the last state put back it works, and the payment is still counted.
    A gate whose resolve takes the state beside whatever its activation fails here."""
    x = g2_mandate(tmp_path)
    other = json.dumps(g2_other_activation(x.state())).encode()
    g2_pay(x, "p1", 5)
    g2_rotate(x)
    put_back(x, other)
    assert g2_post(x, "c9", 6, INSPECT).returncode == 2
    before = state_bytes(x), x.last.read_bytes()
    r = g2_resolve(x, "c9", 7, "--executed", "--at", g1_at(6, 1))
    assert g2_said(r) == (2, held(G2_OTHER_LAST.format(x.last)))
    assert (state_bytes(x), x.last.read_bytes()) == before
    g2_last_to_state(x)
    g2_ok(g2_resolve(x, "c9", 8, "--executed", "--at", g1_at(6, 1)))
    assert g2_said(g2_pre(x, "p2", 9)) == BLOCKED_PAY
    assert g2_history(x) == [("p1", "pay"), ("c9", "inspect")]


def g2_copy_with_a_call_that_waits(tmp_path):
    """A copy of state.json in which the call p0 waits, put back after p0 was resolved as not
    executed and a payment made, with the journal rotated: the mandate and the copy."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p0", 5))
    copy = state_bytes(x)
    g2_ok(g2_resolve(x, "p0", 5, "--not-executed"))
    g2_pay(x, "p1", 6)
    put_back(x, copy)
    g2_rotate(x)
    return x, copy


def test_g2_s7_resolve_does_not_go_on_without_the_state_beside(tmp_path):
    """An older copy with a call that waits, the journal rotated and no state beside: resolve
    --not-executed is held too, and writes neither state. A gate whose resolve goes on with
    state.json writes the older copy as the last state: the payment made since is lost."""
    x, copy = g2_copy_with_a_call_that_waits(tmp_path)
    shutil.rmtree(x.beside)
    r = g2_resolve(x, "p0", 7, "--not-executed")
    assert g2_said(r) == (2, held(G2_NO_LAST.format(x.last)))
    assert state_bytes(x) == copy and not x.last.exists()


@pytest.mark.parametrize("text", ['{"version": 1, "act', '{"version": 1}'],
                         ids=["a piece of JSON", "no state of the gate"])
def test_g2_s7_resolve_does_not_go_on_with_a_broken_state_beside(tmp_path, text):
    """The same with a state beside that is a piece of JSON, or JSON that is no state of the
    gate: resolve is held with its path and writes neither."""
    x, copy = g2_copy_with_a_call_that_waits(tmp_path)
    x.last.write_text(text, encoding="utf-8")
    r = g2_resolve(x, "p0", 7, "--not-executed")
    assert g2_said(r) == (2, held(G2_NOT_A_STATE.format(x.last)))
    assert state_bytes(x) == copy and x.last.read_text(encoding="utf-8") == text


def test_g2_s7_a_state_beside_of_another_activation(tmp_path):
    """The state beside is of another activation and of a later update: held; the way on of
    the reason, the last state of the mandate in both places, and the limit counts the
    payment."""
    x = g2_mandate(tmp_path)
    other = dict(g2_other_activation(x.state()), update=9)
    g2_pay(x, "p1", 5)
    x.last.write_text(json.dumps(other), encoding="utf-8")
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(G2_OTHER_LAST.format(x.last)))
    shutil.copy(x.state_dir / "state.json", x.last)
    assert g2_said(g2_pre(x, "p2", 7)) == BLOCKED_PAY


def test_g2_s0_the_folder_beside_is_for_the_user_of_the_gate_alone(tmp_path):
    """STATE_DIR.last and its folder of marks have the mode 0o700, whatever the umask lets
    through. A gate that makes them with the mode of the umask fails here."""
    before = os.umask(0o022)
    try:
        x = g2_mandate(tmp_path, fresh=True)
        (x.state_dir / "state.json").rename(x.tmp / "kept")
        assert g2_post(x, "p1", 5).returncode == 2
    finally:
        os.umask(before)
    modes = {p.name: oct(p.stat().st_mode & 0o777) for p in (x.beside, x.beside / "unrecorded")}
    assert modes == {"state.last": "0o700", "unrecorded": "0o700"}


def test_g2_s8_an_older_copy_and_its_journal_as_in_stage_26g1(tmp_path):
    """An older copy whose journal is there: held with the reason of stage 26g1, which comes
    first; the last state to put back is the one beside state_dir, and with it the limit
    counts the payment."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_pay(x, "p1", 5)
    put_back(x, copy)
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(STALE_SAID.format("p1")))
    g2_last_to_state(x)
    assert g2_said(g2_pre(x, "p2", 7)) == BLOCKED_PAY


@pytest.mark.parametrize("rotated", [False, True], ids=["the journal there", "the journal rotated"])
def test_g2_s9_resolve_on_the_copy_from_before_the_call(tmp_path, rotated):
    """The way of the operator of stage 26g1: state.json lost while a call runs, its
    PostToolUse left a mark, and the copy from before the call is put back. Held on the mark;
    resolve --executed gives the call to the history, removes the mark and its copy, and the
    limit counts the payment. A gate whose resolve leaves the copy of the mark holds the
    next payment on it instead of the limit, and fails here."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_ok(g2_pre(x, "p1", 5))
    (x.state_dir / "state.json").unlink()
    if rotated:
        g2_rotate(x)
    assert g2_post(x, "p1", 5).returncode == 2
    put_back(x, copy)
    assert g2_said(g2_pre(x, "p2", 6)) == (2, unrecorded("post", "p1"))
    r = g2_resolve(x, "p1", 6, "--executed", "--at", g1_at(5, 1))
    assert r.returncode == 0 and g2_history(x) == [("p1", "pay")], r.stderr
    assert g2_marks(x) == g2_marks(x, x.beside) == []
    assert g2_said(g2_pre(x, "p2", 7)) == BLOCKED_PAY


def test_g2_s10_a_state_of_the_former_gate(tmp_path):
    """A state without the number of its update and without a state beside, as the gate of
    stage 26g1 left it: the gate works on it, and its first update is the update 1, written
    in both places. The former state put back after that update, with the journal rotated, is
    an older copy, of update 0."""
    x = g2_mandate(tmp_path)
    st = x.state()
    del st["update"]
    put_back(x, json.dumps(st).encode())
    former = state_bytes(x)
    shutil.rmtree(x.beside)
    assert g2_said(g2_pre(x, "p1", 5)) == (0, "")
    assert x.state()["update"] == 1 and x.last.read_bytes() == state_bytes(x)
    g2_ok(g2_post(x, "p1", 5))
    put_back(x, former)
    g2_rotate(x)
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(G2_OLDER.format(0, x.last, 2)))


@pytest.mark.parametrize("n, then", [(1, (0, "")), (2, (2, held(G2_WAITS.format("p1"))))],
                         ids=["before the first rename", "between the two"])
def test_g2_s11_pre_stopped_at_one_of_its_two_renames(tmp_path, n, then):
    """pre ends at once before the rename of state.json: nothing is recorded, and the next
    payment is allowed; or between the two renames: state.json is the later one, the call is
    recorded and the next payment waits for it. A gate that holds whenever the two states
    differ fails in the second case."""
    x = g2_mandate(tmp_path)
    x.stop = ("replace", n)
    assert g2_pre(x, "p1", 5).returncode == 99
    x.stop = None
    assert (x.state()["update"], json.loads(x.last.read_text())["update"]) == (n, 1)
    assert g2_said(g2_pre(x, "p2", 6)) == then


def test_g2_s11_post_stopped_between_its_two_renames(tmp_path):
    """A PostToolUse ends at once between the two renames: the event is recorded in
    state.json, and its mark, which was not removed, holds the next payment; resolve
    --executed ends it, and the payment is in the history once."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    x.stop = ("replace", 2)
    assert g2_post(x, "p1", 5).returncode == 99
    x.stop = None
    assert g2_said(g2_pre(x, "p2", 6)) == (2, unrecorded("post", "p1"))
    g2_ok(g2_resolve(x, "p1", 7, "--executed", "--at", g1_at(5, 1)))
    assert g2_said(g2_pre(x, "p2", 8)) == BLOCKED_PAY and g2_history(x) == [("p1", "pay")]


def test_g2_s12_a_state_beside_that_cannot_be_written(tmp_path):
    """A file in the place of the folder beside state_dir, then a folder in the place of the
    temporary file of the state beside: pre is held and state.json stays as it was, since
    neither state takes its place before both are written. Once it can be written again the
    payment is allowed. Then the rename of the state beside fails at a PostToolUse: the
    event says so and keeps its mark. A gate that renames state.json before it writes the
    one beside leaves a later state.json and fails here; so does one that passes over a
    state beside that cannot take its place."""
    x = g2_mandate(tmp_path)
    last = x.last.read_bytes()
    shutil.rmtree(x.beside)
    x.beside.write_text("a file in the place of the folder", encoding="utf-8")
    before = state_bytes(x)
    assert g2_pre(x, "p1", 5).returncode == 2 and state_bytes(x) == before
    x.beside.unlink()
    x.beside.mkdir()
    x.last.write_bytes(last)
    (x.beside / "state.json.tmp").mkdir()
    assert g2_pre(x, "p1", 6).returncode == 2
    assert (state_bytes(x), x.last.read_bytes()) == (before, last)
    (x.beside / "state.json.tmp").rmdir()
    assert g2_said(g2_pre(x, "p1", 7)) == (0, "")
    x.stop = ("replace!", 2)
    r = g2_post(x, "p1", 8)
    x.stop = None
    assert r.returncode == 2 and g2_marks(x) == ["post"] and "made by the test" in r.stderr


def test_g2_s13_controls_and_an_older_copy_without_an_effect(tmp_path):
    """Controls: a PreToolUse that comes again, once the operator has resolved the call, a
    PermissionDenied and resolve --not-executed each leave the gate working, and record-effect
    is recorded. Then the copy
    from before the effect put back, with the journal rotated: held, and with the last state
    put back the limit counts the effect."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    put_back(x, state_bytes(x))
    text = raw_hook(x, "PreToolUse", PAY, "p1", '{"to": "x", "amount": Infinity}')
    assert g2_run(x, ["pre"], g1_at(5, 30), text).returncode == 2
    g2_ok(g2_resolve(x, "p1", 6, "--not-executed"))
    assert g2_said(g2_pre(x, "p2", 6)) == (0, "")
    g2_ok(g2_denied(x, "p2", 6))
    assert g2_said(g2_pre(x, "p3", 7)) == (0, "")
    g2_ok(g2_resolve(x, "p3", 7, "--not-executed"))
    assert g2_said(g2_pre(x, "p4", 30)) == (0, "")
    g2_pre(x, "p5", 50)
    g2_ok(g2_resolve(x, "p4", 51, "--not-executed"))
    (x.tmp / "in.json").write_text(json.dumps(CENT), encoding="utf-8")
    copy = state_bytes(x)
    r = g2_run(x, ["record-effect", "e1", "--tool", PAY, "--input", str(x.tmp / "in.json")],
               g1_at(52))
    assert r.returncode == 0 and g2_history(x) == [("e1", "pay")], r.stderr
    put_back(x, copy)
    g2_rotate(x)
    assert g2_said(g2_pre(x, "p6", 53)) == (2, held(g2_older(x)))
    g2_last_to_state(x)
    assert g2_said(g2_pre(x, "p6", 54)) == BLOCKED_PAY


def g2_not_read(x, path, mode):
    """The file path gets a mode with which the user of the gate may not open it for
    reading. The system does not refuse root, so for root the gate runs with an open that
    refuses the file as the system would (G2_NOT_READ)."""
    path.chmod(mode)
    if hasattr(os, "geteuid") and os.geteuid() == 0:
        x.unread = path


def test_g2_s14_an_older_copy_and_a_journal_that_cannot_be_read(tmp_path):
    """An older copy, and a journal that the hook can write and not read (mode 0o200): the
    journal says nothing, and the number of the update holds the next payment; with the last
    state put back the limit counts the payment, and its line is written."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_pay(x, "p1", 5)
    put_back(x, copy)
    g2_not_read(x, x.state_dir / "log.jsonl", 0o200)
    try:
        assert g2_said(g2_pre(x, "p2", 6)) == (2, held(g2_older(x)))
        g2_last_to_state(x)
        assert g2_said(g2_pre(x, "p2", 7)) == BLOCKED_PAY
    finally:
        (x.state_dir / "log.jsonl").chmod(0o600)
    assert last_line(x)["event"] == "held"


def test_g2_s14_an_older_copy_and_a_state_beside_that_cannot_be_opened(tmp_path):
    """An older copy, the journal rotated, and a state beside that the hook may not open
    (mode 0o000): held. A gate that passes over a state beside that it cannot open allows
    the payment and fails here."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_pay(x, "p1", 5)
    put_back(x, copy)
    g2_rotate(x)
    g2_not_read(x, x.last, 0o000)
    try:
        r = g2_pre(x, "p2", 6)
    finally:
        x.last.chmod(0o600)
    assert r.returncode == 2 and "PermissionError" in first(r), r.stderr
    assert state_bytes(x) == copy


def test_g2_s15_the_mark_of_a_mapped_server_holds_the_action_of_the_last_state(tmp_path):
    """What marked_entry reads, without the lock, beside a process that writes: a state.json
    from before an update and the state beside from after it. The mark of the PostToolUse of
    a call of a mapped server holds the action decided, pay, which only the last state
    knows. A gate that looks for the entry of the mark in state.json alone writes the action
    of the unknown_tool, and fails here."""
    x = g2_mandate(tmp_path, mapped=True)
    copy = state_bytes(x)
    g2_ok(g2_pre(x, "p1", 5, G2_CLICK))
    put_back(x, copy)
    assert g2_post(x, "p1", 5, G2_CLICK).returncode == 2
    for d in (x.state_dir, x.beside):
        marks = [json.loads((d / "unrecorded" / n).read_text(encoding="utf-8"))
                 for n in os.listdir(d / "unrecorded")]
        assert [k["action"] for k in marks] == ["pay"]


@pytest.mark.parametrize("calls", [1, 2])
def test_g2_s16_state_dir_put_back_from_a_copy_made_before_the_marks(tmp_path, calls):
    """Each call is recorded as not executed; its late PostToolUse comes while state.json is
    lost and leaves a mark and the copy of it beside state_dir; then the whole of state_dir is
    put back from a copy made before the marks. The next payment is held on the copy of the
    first mark, gate.py status works, resolve --executed gives each call to the history once
    and removes the copies, and the limit counts them. A gate that makes no copy of a mark,
    or does not read the copies, allows the next payment and fails here."""
    x = g2_mandate(tmp_path)
    tids = [f"p{k + 1}" for k in range(calls)]
    for k, tid in enumerate(tids):
        g2_ok(g2_pre(x, tid, 5 + k))
        g2_ok(g2_denied(x, tid, 5 + k))
    g2_folder(x, "copy")
    (x.state_dir / "state.json").unlink()
    assert [g2_post(x, tid, 10 + k).returncode for k, tid in enumerate(tids)] == [2] * calls
    assert g2_marks(x) == g2_marks(x, x.beside) == ["post"] * calls
    g2_folder_back(x, "copy")
    assert g2_marks(x) == []
    assert g2_said(g2_pre(x, "p8", 20)) == (2, unrecorded("post", "p1"))
    assert g2_run(x, ["status"], g1_at(20, 30)).returncode == 0
    for k, tid in enumerate(tids):
        g2_ok(g2_resolve(x, tid, 21 + k, "--executed", "--at", g1_at(5 + k, 30)))
    assert g2_history(x) == [(tid, "pay") for tid in tids] and g2_marks(x, x.beside) == []
    assert g2_said(g2_pre(x, "p9", 30)) == BLOCKED_PAY


@pytest.mark.parametrize("gone", [False, True], ids=["state_dir put back", "state_dir gone"])
def test_g2_s16_the_mark_of_a_call_that_the_gate_did_not_allow(tmp_path, gone):
    """The PostToolUse of a call without a record, while state.json is lost: its mark is lost
    with state_dir, which is put back from a copy made before it, or is gone, a lost state
    whose way on is the last state copied to state.json. The next payment is held on the
    copy of the mark; resolved, the call is in the history and the limit counts it."""
    x = g2_mandate(tmp_path)
    g2_folder(x, "copy")
    (x.state_dir / "state.json").unlink()
    assert g2_post(x, "z1", 5).returncode == 2
    if gone:
        shutil.rmtree(x.state_dir)
        assert g2_said(g2_pre(x, "p1", 6)) == (2, held(G2_LOST_LAST.format(x.last)))
        g2_last_to_state(x)
    else:
        g2_folder_back(x, "copy")
    assert g2_said(g2_pre(x, "p1", 7)) == (2, unrecorded("post", "z1"))
    g2_ok(g2_resolve(x, "z1", 8, "--executed", "--at", g1_at(5, 1)))
    assert g2_said(g2_pre(x, "p1", 9)) == BLOCKED_PAY and g2_history(x) == [("z1", "pay")]


def test_g2_s16_the_mark_of_a_failure_has_its_copy(tmp_path):
    """The same for a late PostToolUseFailure with another input, after which the call may
    have run: with state_dir put back without its mark, the next payment is held on the
    copy. A gate that copies only the mark of a PostToolUse fails here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_denied(x, "p1", 5))
    g2_folder(x, "copy")
    (x.state_dir / "state.json").unlink()
    assert g2_failure(x, "p1", 10, tool_input=G2_BOB).returncode == 2
    g2_folder_back(x, "copy")
    assert g2_said(g2_pre(x, "p2", 11)) == (2, unrecorded("failure", "p1"))


def g2_denied_call(tmp_path):
    """A mandate whose call p1 is recorded as not executed, after its PermissionDenied."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_denied(x, "p1", 5))
    return x


def test_g2_s17_a_late_posttooluse_that_does_not_get_the_lock(tmp_path):
    """A late PostToolUse while another command keeps the lock: not recorded, a mark and its
    copy; with state_dir put back from a copy made before it, the next payment is held on
    the copy."""
    x = g2_denied_call(tmp_path)
    g2_folder(x, "copy")
    g2_no_lock(x, g2_post, "p1", 10)
    assert g2_marks(x) == g2_marks(x, x.beside) == ["post"]
    g2_folder_back(x, "copy")
    assert g2_said(g2_pre(x, "p2", 11)) == (2, unrecorded("post", "p1"))


@pytest.mark.parametrize("bad", ["beside", "state_dir"])
def test_g2_s17_one_of_the_two_marks_cannot_be_made(tmp_path, bad):
    """A file in the place of one of the two folders of marks, and the event does not get
    the lock: the other mark is there, no reason says that none was created, and once the
    folder is mended the next payment is held on the mark. A gate that makes no mark without
    its copy, or fails on a copy that cannot be made, fails here."""
    x = g2_denied_call(tmp_path)
    where, other = (x.beside, x.state_dir) if bad == "beside" else (x.state_dir, x.beside)
    shutil.rmtree(where / "unrecorded", ignore_errors=True)
    (where / "unrecorded").write_text("a file in the place of the folder", encoding="utf-8")
    r = g2_no_lock(x, g2_post, "p1", 10)
    assert g2_marks(x, other) == ["post"] and "was not created" not in r.stderr, r.stderr
    (where / "unrecorded").unlink()
    assert g2_said(g2_pre(x, "p2", 11)) == (2, unrecorded("post", "p1"))


def test_g2_s17_two_events_of_a_call_that_are_not_recorded(tmp_path):
    """Two PostToolUse of one call, neither recorded: each has its mark and its copy, the
    second under a name of its own; resolve --drop-mark removes the four, and the call is as
    it was: the next payment waits for it."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    for minute in (6, 7):
        g2_no_lock(x, g2_post, "p1", minute)
    assert (len(g2_marks(x)), len(g2_marks(x, x.beside))) == (2, 2)
    g2_ok(g2_resolve(x, "p1", 8, "--drop-mark"))
    assert g2_marks(x) == g2_marks(x, x.beside) == []
    assert g2_said(g2_pre(x, "p2", 9)) == (2, held(G2_WAITS.format("p1")))


def test_g2_s17_the_folder_beside_put_back_with_a_mark_resolved_since(tmp_path):
    """STATE_DIR.last put back from a copy with the copy of a mark that was resolved since:
    held on it; resolved again, the payment is in the history once."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_no_lock(x, g2_post, "p1", 6)
    shutil.copytree(x.beside, x.tmp / "beside copy")
    g2_ok(g2_resolve(x, "p1", 7, "--executed", "--at", g1_at(6, 1)))
    shutil.rmtree(x.beside)
    shutil.copytree(x.tmp / "beside copy", x.beside)
    assert g2_said(g2_pre(x, "p2", 8)) == (2, unrecorded("post", "p1"))
    g2_ok(g2_resolve(x, "p1", 9, "--executed", "--at", g1_at(6, 1)))
    assert g2_said(g2_pre(x, "p2", 10)) == BLOCKED_PAY and g2_history(x) == [("p1", "pay")]


def test_g2_s17_stopped_between_the_copy_of_the_mark_and_the_mark(tmp_path):
    """A late PostToolUse ends at once between its two links: the copy beside state_dir is
    made first, so it is there, also with state_dir put back from an earlier copy, and the
    next payment is held on it; resolved, the payment is counted once. A gate that makes the
    mark first and the copy after it has, here, a mark that goes with state_dir, and fails."""
    x = g2_denied_call(tmp_path)
    g2_folder(x, "copy")
    x.stop = ("link", 2)
    assert g2_post(x, "p1", 10).returncode == 99
    x.stop = None
    assert (g2_marks(x), g2_marks(x, x.beside)) == ([], ["post"])
    g2_folder_back(x, "copy")
    assert g2_said(g2_pre(x, "p2", 11)) == (2, unrecorded("post", "p1"))
    g2_ok(g2_resolve(x, "p1", 12, "--executed", "--at", g1_at(10, 1)))
    assert g2_said(g2_pre(x, "p2", 13)) == BLOCKED_PAY and g2_history(x) == [("p1", "pay")]


def test_g2_s17_stopped_between_the_removal_of_the_mark_and_of_the_copy(tmp_path):
    """A PostToolUse ends at once when it is recorded and its mark removed, before the copy
    is (the fourth unlink: the two temporary files, the mark, the copy): the next payment is
    held on the copy; resolved, the payment is counted once and no copy stays."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    x.stop = ("unlink", 4)
    assert g2_post(x, "p1", 5).returncode == 99
    x.stop = None
    assert (g2_marks(x), g2_marks(x, x.beside), g2_history(x)) == ([], ["post"], [("p1", "pay")])
    assert g2_said(g2_pre(x, "p2", 6)) == (2, unrecorded("post", "p1"))
    g2_ok(g2_resolve(x, "p1", 7, "--executed", "--at", g1_at(5, 1)))
    assert g2_said(g2_pre(x, "p2", 8)) == BLOCKED_PAY
    assert g2_history(x) == [("p1", "pay")] and g2_marks(x, x.beside) == []


def test_g2_s17_the_folder_beside_cannot_be_looked_at(tmp_path):
    """STATE_DIR.last is a link that leads to a name too long, so that looking at it fails (a
    folder behind a closed folder and a disk that went away are the same): the event that
    does not get the lock leaves its mark all the same, and once the folder is back the next
    payment is held on the mark. A gate whose mark depends on looking at the folder beside
    fails here."""
    x = g2_denied_call(tmp_path)
    x.beside.rename(x.tmp / "kept")
    x.beside.symlink_to("x" * 300)
    g2_no_lock(x, g2_post, "p1", 10)
    assert g2_marks(x) == ["post"]
    x.beside.unlink()
    (x.tmp / "kept").rename(x.beside)
    assert g2_said(g2_pre(x, "p2", 11)) == (2, unrecorded("post", "p1"))


def g2_two_events_of_one_name(tmp_path, first_input, second_input, broken=None):
    """Two events of one call, at one moment of the clock for the second of them, each with
    an input of its own, whose mark and copy have one name: the first left its mark while
    STATE_DIR.last was not there, the copy of the second got the name of it, and state_dir was
    put back from a copy made between the two. broken: the mark of the first, or the copy of
    the second, cannot be read."""
    x = g2_mandate(tmp_path, args=True)
    g2_ok(g2_pre(x, "p1", 5, tool_input={"n": 1}))
    x.beside.rename(x.tmp / "kept")
    g2_no_lock(x, g2_post, "p1", 6, tool_input=first_input)
    if broken == "mark":
        for n in os.listdir(x.state_dir / "unrecorded"):
            (x.state_dir / "unrecorded" / n).write_text("{", encoding="utf-8")
    g2_folder(x, "copy")
    (x.tmp / "kept").rename(x.beside)
    g2_no_lock(x, g2_post, "p1", 6 if broken is None else 7, tool_input=second_input)
    g2_folder_back(x, "copy")
    assert sorted(os.listdir(x.state_dir / "unrecorded")) == sorted(os.listdir(x.beside / "unrecorded"))
    if broken == "copy":
        for n in os.listdir(x.beside / "unrecorded"):
            (x.beside / "unrecorded" / n).write_text("{", encoding="utf-8")
    return x


def test_g2_s17_a_mark_and_a_copy_of_one_name_with_two_inputs(tmp_path):
    """A mark and a copy of one name, one event and one moment, with two inputs, are two
    events: resolve --executed gives the history no input, removes both, and every action
    is held, since the specification reads an argument. A gate that takes a mark and a copy
    of one name for one mark, or compares only the event and the moment, gives the history
    the input of one of them and fails here."""
    x = g2_two_events_of_one_name(tmp_path, {"n": 1}, {"n": 2})
    r = g2_resolve(x, "p1", 8, "--executed", "--at", g1_at(6, 1))
    assert r.returncode == 0 and g2_inputs(x) == [None], r.stderr
    assert g2_marks(x) == g2_marks(x, x.beside) == []
    r = g2_pre(x, "p2", 9, tool_input={"n": 2})
    assert r.returncode == 2 and "has unknown arguments" in r.stderr


def test_g2_s17_a_mark_that_cannot_be_read_and_its_copy_that_can(tmp_path):
    """A mark that cannot be read, and beside it a copy of its name that can: they may be of
    two events of the call, so the input is not known, as for a mark that cannot be read
    before the stage. The next payment is held with the reason of the copy; resolve gives
    the call to the history without its input and removes both."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_no_lock(x, g2_post, "p1", 6)
    for n in os.listdir(x.state_dir / "unrecorded"):
        (x.state_dir / "unrecorded" / n).write_text("{", encoding="utf-8")
    assert g2_said(g2_pre(x, "p2", 7)) == (2, unrecorded("post", "p1"))
    r = g2_resolve(x, "p1", 8, "--executed", "--at", g1_at(6, 1))
    assert r.returncode == 0 and g2_inputs(x) == [None], r.stderr
    assert g2_marks(x) == g2_marks(x, x.beside) == []


@pytest.mark.parametrize("which", ["mark", "copy"])
def test_g2_s17_a_mark_and_a_copy_of_another_event_one_of_them_unreadable(tmp_path, which):
    """The same, and they are of two events with two inputs: the mark of the first cannot be
    read, and the call may have been executed with its input; or the copy of the second
    cannot. The input of the call is not known, and the payment that the event which cannot
    be read may have made is not allowed again. A gate for which a mark that cannot be read
    and a copy of its name are one mark loses that event and fails here."""
    x = g2_two_events_of_one_name(tmp_path, {"n": 2}, {"n": 1}, broken=which)
    r = g2_resolve(x, "p1", 8, "--executed", "--at", g1_at(6, 1))
    assert r.returncode == 0 and g2_inputs(x) == [None], r.stderr
    assert g2_marks(x) == g2_marks(x, x.beside) == []
    r = g2_pre(x, "p2", 9, tool_input={"n": 2 if which == "mark" else 1})
    assert r.returncode == 2 and "has unknown arguments" in r.stderr


def test_g2_s18_an_event_that_is_recorded_leaves_no_mark_and_no_copy(tmp_path):
    """Controls: a late PostToolUse that is recorded leaves neither its mark nor the copy of
    it, and the call is in conflict as before the stage; and a copy that cannot be made, a
    file in the place of the folder, does not stop the event from being recorded. A gate
    that removes the mark and leaves its copy fails here."""
    x = g2_denied_call(tmp_path / "a")
    assert g2_said(g2_post(x, "p1", 10)) == (0, "")
    assert g2_marks(x) == g2_marks(x, x.beside) == []
    r = g2_pre(x, "p2", 11)
    assert r.returncode == 2 and "conflict on the call p1" in first(r)
    x = g2_mandate(tmp_path / "b")
    g2_ok(g2_pre(x, "p1", 5))
    (x.beside / "unrecorded").write_text("a file in the place of the folder", encoding="utf-8")
    assert g2_said(g2_post(x, "p1", 5)) == (0, "") and g2_history(x) == [("p1", "pay")]


def test_g2_s19_the_operator_is_told_of_the_state_beside(tmp_path):
    """An agent that can write STATE_DIR.last could have put a state there, so the operator
    is told of it before resolve and at it: with a mark and an older copy the next payment is
    held on the mark, and the reason of the older copy is on the lines after it; resolve
    says on standard output that it works on the last state, and says nothing of it once
    both are the same. A gate that hides the older copy behind the mark, or whose resolve
    takes the state beside in silence, fails here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    copy = state_bytes(x)
    g2_ok(g2_post(x, "p1", 5))
    put_back(x, copy)
    g2_rotate(x)
    assert g2_post(x, "c9", 6, INSPECT).returncode == 2
    r = g2_pre(x, "p2", 7)
    assert g2_said(r) == (2, unrecorded("post", "c9")) and g2_older(x) in r.stderr
    taken = G2_TAKEN.format(2, x.last, 3)
    r = g2_resolve(x, "c9", 8, "--executed", "--at", g1_at(6, 1))
    assert r.returncode == 0 and r.stdout.splitlines()[:1] == [taken], (r.stdout, r.stderr)
    r = g2_resolve(x, "c9", 9, "--executed", "--at", g1_at(6, 1))
    assert "works on the last state" not in r.stdout


def test_g2_s20_the_other_commands_on_an_older_copy(tmp_path):
    """On an older copy with the journal rotated: record-effect is held and writes nothing;
    resolve --drop-mark, which reads no state, works and removes the mark and its copy, and
    the older copy still holds; with a mark and no state beside the reason is that of the
    state, not the mark. A gate whose record-effect takes the state beside, one that refuses
    --drop-mark on an older copy, and one whose mark hides every reason of the state fail
    here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p0", 5))
    copy = state_bytes(x)
    g2_ok(g2_post(x, "p0", 5))
    put_back(x, copy)
    g2_rotate(x)
    (x.tmp / "in.json").write_text(json.dumps(CENT), encoding="utf-8")
    r = g2_run(x, ["record-effect", "e1", "--tool", PAY, "--input", str(x.tmp / "in.json")], g1_at(6))
    assert g2_said(r) == (2, held(g2_older(x))) and state_bytes(x) == copy
    assert g2_post(x, "c9", 7, INSPECT).returncode == 2
    r = g2_resolve(x, "c9", 8, "--drop-mark")
    assert r.returncode == 0 and g2_marks(x) == g2_marks(x, x.beside) == [], r.stderr
    assert r.stdout == "" and state_bytes(x) == copy
    assert g2_said(g2_pre(x, "p2", 9)) == (2, held(g2_older(x)))
    assert g2_post(x, "c9", 10, INSPECT).returncode == 2
    shutil.rmtree(x.beside)
    assert g2_said(g2_pre(x, "p2", 11)) == (2, held(G2_NO_LAST.format(x.last)))


def test_g2_s20_a_state_whose_update_is_no_number(tmp_path):
    """The number of the update is an integer from 0 up: a string, true, a negative number
    and 1.0 are not, and the file is no state of the gate. A gate that does not check the
    key fails on a comparison, or takes true for 1."""
    x = g2_mandate(tmp_path)
    st = x.state()
    for value in ("7", True, -1, 1.0):
        put_back(x, json.dumps(dict(st, update=value)).encode())
        said = held(G2_NOT_A_STATE.format(x.state_dir / "state.json"))
        assert g2_said(g2_pre(x, "p1", 5)) == (2, said), value
    put_back(x, json.dumps(st).encode())
    assert g2_said(g2_pre(x, "p1", 6)) == (0, "")


@pytest.mark.parametrize("how", ["gone", "broken", "another"])
def test_g2_s21_no_event_is_recorded_while_the_state_beside_is_not_the_last(tmp_path, how):
    """An older copy with the journal rotated, while the state beside is not there, is
    broken or is of another activation: record-effect is held, and a PostToolUse, a
    PostToolUseFailure and a PermissionDenied are not recorded, as a decision is held, and
    write over neither state; written, the older copy would become the last state, and the
    payment made since would be lost. The marks stay, each with its copy where the folder is
    there. With the last state put back beside and the marks resolved the payment is still
    counted. A gate that records an event after a call, or an effect, in any of the three
    cases fails here, and so does one whose mark of a PermissionDenied has no copy."""
    x = g2_mandate(tmp_path)
    copy = state_bytes(x)
    g2_pay(x, "p1", 5)
    g2_ok(g2_pre(x, "c1", 6, INSPECT))
    last = x.last.read_bytes()
    put_back(x, copy)
    g2_rotate(x)
    reason = {"gone": G2_NO_LAST, "broken": G2_NOT_A_STATE, "another": G2_OTHER_LAST}[how].format(x.last)
    if how == "gone":
        shutil.rmtree(x.beside)
    elif how == "broken":
        x.last.write_text('{"version": 1, "act', encoding="utf-8")
    else:
        x.last.write_text(json.dumps(g2_other_activation(json.loads(last))), encoding="utf-8")
    beside = x.last.read_bytes() if x.last.exists() else None

    def as_they_were():
        return state_bytes(x) == copy and (x.last.read_bytes() if x.last.exists() else None) == beside
    (x.tmp / "in.json").write_text(json.dumps(CENT), encoding="utf-8")
    r = g2_run(x, ["record-effect", "e1", "--tool", INSPECT, "--input", str(x.tmp / "in.json")], g1_at(7))
    assert g2_said(r) == (2, held(reason)) and as_they_were()
    for r in (g2_post(x, "c1", 8, INSPECT), g2_failure(x, "c2", 8, INSPECT), g2_denied(x, "c3", 8)):
        assert g2_said(r) == (2, NOT_RECORDED + reason) and as_they_were()
    assert g2_marks(x) == ["denied", "failure", "post"]
    assert how == "gone" or g2_marks(x, x.beside) == ["denied", "failure", "post"]
    x.beside.mkdir(exist_ok=True)
    x.last.write_bytes(last)
    g2_ok(g2_resolve(x, "c1", 9, "--executed", "--at", g1_at(8, 1)))
    for tid in ("c2", "c3"):
        g2_ok(g2_resolve(x, tid, 9, "--drop-mark"))
    assert g2_said(g2_pre(x, "p2", 10)) == BLOCKED_PAY
    assert g2_history(x) == [("p1", "pay"), ("c1", "inspect")]


def test_g2_s22_a_state_later_than_the_state_beside(tmp_path):
    """record-effect ends at once between its two renames: state.json is the later one.
    resolve works on state.json, keeps the effect and says nothing of the state beside, and
    the limit counts the effect. A gate whose resolve takes the state beside whenever the
    two differ loses the effect and fails here."""
    x = g2_mandate(tmp_path)
    (x.tmp / "in.json").write_text(json.dumps(CENT), encoding="utf-8")
    x.stop = ("replace", 2)
    r = g2_run(x, ["record-effect", "e1", "--tool", PAY, "--input", str(x.tmp / "in.json")], g1_at(5))
    x.stop = None
    assert r.returncode == 99
    g2_no_lock(x, g2_post, "c9", 6, INSPECT)
    r = g2_resolve(x, "c9", 7, "--executed", "--at", g1_at(6, 1))
    assert r.returncode == 0 and g2_history(x) == [("e1", "pay"), ("c9", "inspect")], r.stderr
    assert "the last state" not in r.stdout
    assert g2_said(g2_pre(x, "p2", 8)) == BLOCKED_PAY


G2_FORMS = [
    pytest.param(False, G2_ERROR, True, id="not atomic, isError true"),
    pytest.param(False, G2_NO_ERROR, False, id="not atomic, isError false"),
    pytest.param(True, G2_ERROR, True, id="atomic, isError true"),
    pytest.param(True, G2_NO_ERROR, False, id="atomic, isError false"),
    pytest.param(True, {"isError": "true"}, True, id='isError "true"'),
    pytest.param(True, {"isError": 1}, True, id="isError 1"),
    pytest.param(True, {"isError": None}, True, id="isError null"),
    pytest.param(True, {"isError": 0}, True, id="isError 0"),
    pytest.param(True, G2_ERROR["content"], False, id="a list of parts"),
    pytest.param(True, "timeout", False, id="a string"),
    pytest.param(True, "none", False, id="no tool_response")]


@pytest.mark.parametrize("atomic, response, error", G2_FORMS)
def test_g2_e1_a_posttooluse_whose_tool_response_has_iserror(tmp_path, atomic, response, error):
    """A PostToolUse whose tool_response is an object with the key isError and any value but
    false: the outcome of the call is unknown, whatever the configuration declares for the
    tool, the record says that an answer came, and the next payment is held with the reason.
    isError false, a tool_response that is no object and no tool_response are an execution,
    and the limit counts it. A gate for which such an answer is an execution allows nothing
    more and fails here in the first form; so do one that takes it, for an atomic tool, for a
    call not executed, one for which only true is an error, and one for which 0 is none."""
    x = g2_mandate(tmp_path, atomic=atomic)
    g2_ok(g2_pre(x, "p1", 5))
    assert g2_said(g2_post(x, "p1", 5, response=response)) == (0, "")
    st = x.state()
    if error:
        rec = st["unknown"]["p1"]
        assert (rec["why"], rec["answered"], rec["post_input"], st["history"]) == (
            G2_WHY_ERROR, True, CENT, [])
        assert g2_said(g2_pre(x, "p2", 6)) == (2, held(G2_UNKNOWN.format("p1", G2_WHY_ERROR)))
    else:
        assert g2_history(x) == [("p1", "pay")] and st["unknown"] == {}
        assert g2_said(g2_pre(x, "p2", 6)) == BLOCKED_PAY


@pytest.mark.parametrize("response", [G2_ERROR, G2_NO_ERROR], ids=["isError true", "isError false"])
def test_g2_e1_an_answer_with_another_input(tmp_path, response):
    """An answer with another input than that of PreToolUse, with an error or without: which
    input was executed is not known, the reason is that of the two inputs and the other
    input is kept. A gate that takes an answer with an error and another input for one with
    the input decided fails here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=response, tool_input=G2_BOB))
    why = "the input of PostToolUse differs from the input of PreToolUse"
    assert g2_said(g2_pre(x, "p2", 6)) == (2, held(G2_UNKNOWN.format("p1", why)))
    assert x.state()["unknown"]["p1"]["post_input"] == G2_BOB


@pytest.mark.parametrize("atomic", [False, True], ids=["not atomic", "atomic"])
@pytest.mark.parametrize("error", [True, False], ids=["an error", "no error"])
def test_g2_e2_the_check_before_a_payment_answered_with_an_error(tmp_path, atomic, error):
    """A payment needs an inspection within the hour before it. The inspection answered with
    an error: it is not known whether it was made, and the payment is held; answered without
    one, the payment is allowed. A gate for which an answer with an error is an execution
    allows the payment after a check that failed, and fails here."""
    x = g2_mandate(tmp_path, atomic=atomic, needs_check=True)
    assert g2_said(g2_pre(x, "p0", 4)) == G2_NOT_CHECKED
    g2_ok(g2_pre(x, "c1", 5, INSPECT))
    answer = G2_ERROR if error else {"content": [{"type": "text", "text": "ok"}]}
    g2_ok(g2_post(x, "c1", 5, INSPECT, response=answer))
    said = (2, held(G2_UNKNOWN.format("c1", G2_WHY_ERROR))) if error else (0, "")
    assert g2_said(g2_pre(x, "p1", 6)) == said


@pytest.mark.parametrize("kind, then", [("not", (0, "")), ("yes", BLOCKED_PAY)],
                         ids=["not executed", "executed"])
def test_g2_e3_the_host_module_says_the_outcome_after_an_answer_with_an_error(tmp_path, kind, then):
    """After an answer with an error the function outcome of the host module is asked, as
    for a call unknown by an interrupt: what it says is taken, not executed (the next payment
    is allowed) or executed (the limit counts it). A gate that does not ask the module for
    such a call holds the next payment on the unknown call, and fails here."""
    x = g2_mandate(tmp_path, atomic=True, outcome=kind)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    assert g2_said(g2_pre(x, "p2", 6)) == then


@pytest.mark.parametrize("how, then", [(("--executed", "--at", "2026-11-13T09:05:01Z"), BLOCKED_PAY),
                                       (("--not-executed",), (0, ""))],
                         ids=["--executed", "--not-executed"])
def test_g2_e4_resolve_after_an_answer_with_an_error(tmp_path, how, then):
    """The operator settles a call whose answer had an error: executed, and the limit counts
    it; not executed, and the next payment is allowed."""
    x = g2_mandate(tmp_path, atomic=True)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    g2_ok(g2_resolve(x, "p1", 6, *how))
    assert g2_said(g2_pre(x, "p2", 7)) == then


def test_g2_e5_an_answer_with_an_error_for_a_call_that_does_not_wait(tmp_path):
    """An answer with an error for a call unknown by the time stays unknown, with the reason
    of the answer; for a call recorded as not executed, after the failure of an atomic tool,
    it makes the call unknown again. A gate that knows an answer with an error only for a
    pending call records an execution in both cases and fails here."""
    x = g2_mandate(tmp_path / "a")
    g2_ok(g2_pre(x, "p1", 5))
    assert g2_said(g2_pre(x, "p2", 30)) == (2, held(G2_UNKNOWN.format("p1", G2_BY_TIME)))
    g2_ok(g2_post(x, "p1", 31, response=G2_ERROR))
    assert g2_said(g2_pre(x, "p2", 32)) == (2, held(G2_UNKNOWN.format("p1", G2_WHY_ERROR)))
    assert g2_history(x) == []
    x = g2_mandate(tmp_path / "b", atomic=True)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_failure(x, "p1", 5))
    assert list(x.state()["not_executed"]) == ["p1"]
    g2_ok(g2_post(x, "p1", 6, response=G2_ERROR))
    assert g2_said(g2_pre(x, "p2", 7)) == (2, held(G2_UNKNOWN.format("p1", G2_WHY_ERROR)))


def test_g2_e6_an_answer_with_an_error_for_a_call_without_a_record_or_in_the_history(tmp_path):
    """An answer with an error for a call that the gate did not allow goes into the history
    with a conflict, and for a call in the history it is a conflict, both as a PostToolUse
    without an error is before the stage: the tool was called. A gate that writes only a line
    of the journal for such an answer fails here."""
    x = g2_mandate(tmp_path / "a")
    assert g2_said(g2_post(x, "z1", 5, response=G2_ERROR)) == (0, "")
    r = g2_pre(x, "p1", 6)
    assert g2_history(x) == [("z1", "pay")]
    assert r.returncode == 2 and "conflict on the call z1" in first(r)
    x = g2_mandate(tmp_path / "b")
    g2_pay(x, "p1", 5)
    assert g2_said(g2_post(x, "p1", 6, response=G2_ERROR)) == (0, "")
    r = g2_pre(x, "p2", 7)
    assert g2_history(x) == [("p1", "pay")]
    assert r.returncode == 2 and "conflict on the call p1" in first(r)


@pytest.mark.parametrize("event", ["post", "failure"])
def test_g2_e7_another_input_first_then_an_answer_with_an_error(tmp_path, event):
    """An event with another input, after which the call has run or may have run, then an
    answer with an error with the input decided: as in stage 26g1 the call is in the history
    without its input, and neither the host module, which says not executed, nor the operator
    can take it back. A gate whose answer with an error makes the call unknown again, to be
    settled as not executed, fails here."""
    x = g2_mandate(tmp_path, outcome="not")
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok((g2_post if event == "post" else g2_failure)(x, "p1", 5, tool_input=G2_BOB))
    g2_ok(g2_post(x, "p1", 6, response=G2_ERROR))
    assert [(e["tool_use_id"], e["tool_input"]) for e in x.state()["history"]] == [("p1", None)]
    assert g2_resolve(x, "p1", 7, "--not-executed").returncode == 2
    assert g2_pre(x, "p2", 8).returncode == 2


def test_g2_e7_an_answer_with_an_error_then_a_posttooluse_with_another_input(tmp_path):
    """An answer with an error, then a PostToolUse with another input: the call was
    executed; resolve --not-executed is refused and the next payment is held."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    g2_ok(g2_post(x, "p1", 6, tool_input=G2_BOB))
    assert g2_resolve(x, "p1", 7, "--not-executed").returncode == 2
    assert g2_pre(x, "p2", 8).returncode == 2 and g2_history(x) == [("p1", "pay")]


@pytest.mark.parametrize("events", [
    pytest.param((("post", 1, False), ("post", 2, True)), id="another input, then an error"),
    pytest.param((("post", 2, True), ("post", 1, False)), id="an error, then another input"),
    pytest.param((("post", 2, True), ("failure", 1, False)),
                 id="an error, then a failure with another input")])
def test_g2_e8_two_inputs_one_of_them_of_an_answer_with_an_error(tmp_path, events):
    """Events of the call pay(2) with two inputs, one of them an answer with an error, in a
    specification that reads the argument: which input was executed is not known, as in
    stage 26g1; the call goes into the history without an input, at the event or at resolve
    --executed, and every action is held. A gate that does not keep the input of an answer
    with an error gives the history the input of the other event and fails here."""
    x = g2_mandate(tmp_path, args=True)
    g2_ok(g2_pre(x, "p1", 5, tool_input={"n": 2}))
    for k, (event, n, error) in enumerate(events):
        g2_ok(g2_post(x, "p1", 6 + k, tool_input={"n": n}, response=G2_ERROR if error else None)
              if event == "post" else g2_failure(x, "p1", 6 + k, tool_input={"n": n}))
    st = x.state()
    if not st["history"] or st["conflicts"]:
        g2_ok(g2_resolve(x, "p1", 9, "--executed", "--at", g1_at(6, 1)))
    assert g2_inputs(x) == [None]
    r = g2_pre(x, "p2", 10, tool_input={"n": 2})
    assert r.returncode == 2 and "has unknown arguments" in r.stderr


def test_g2_e9_the_journal_and_the_module_at_an_answer_with_an_error(tmp_path):
    """The answer with an error has its line unknown in the journal, with the reason, and the
    host module is asked for the outcome at the answer, not at the next decision: here it
    says not executed, and the state has the call as not executed at once."""
    x = g2_mandate(tmp_path, outcome="not")
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    lines = [y for y in x.log() if y["event"] == "unknown"]
    assert [(y["tool_use_id"], y["tool_name"], y["why"]) for y in lines] == [("p1", PAY, G2_WHY_ERROR)]
    st = x.state()
    assert list(st["not_executed"]) == ["p1"] and st["unknown"] == {}


@pytest.mark.parametrize("given", [True, False], ids=["decided with an input", "decided without"])
def test_g2_e10_the_module_is_not_asked_after_another_input(tmp_path, given):
    """An answer with an error, which the module cannot settle yet, then a failure with
    another input: the module, which would now say of the input decided that it was not
    executed, is not asked, and the next payment is held. A gate that asks the module after
    an answer with an error whatever came later allows the payment and fails here; so does
    one that sees no second input for a call decided without an input."""
    x = g2_mandate(tmp_path, outcome="later")
    decided = CENT if given else None
    g2_ok(g2_pre(x, "p1", 5, tool_input=decided))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR, tool_input=decided))
    g2_ok(g2_failure(x, "p1", 6, tool_input=G2_BOB))
    (x.tmp / "facts.jsonl.asked").touch()
    assert g2_pre(x, "p2", 7).returncode == 2
    assert list(x.state()["unknown"]) == ["p1"]


@pytest.mark.parametrize("events", [
    pytest.param(((G2_TYPE, None), (G2_CLICK, G2_ERROR)), id="a PostToolUse of another tool, then an error"),
    pytest.param(((G2_TYPE, G2_ERROR),), id="an error of another tool")])
def test_g2_e11_an_event_of_another_tool_of_a_mapped_server(tmp_path, events):
    """A call of a mapped server and an event of another tool with the same input: the host
    module, which says not executed, is not asked, and the next payment is held. A gate that
    takes an answer with an error of another tool for one of the tool of the call fails
    here."""
    x = g2_mandate(tmp_path, mapped=True, outcome="not")
    g2_ok(g2_pre(x, "p1", 5, G2_CLICK))
    for k, (tool, response) in enumerate(events):
        g2_ok(g2_post(x, "p1", 6 + k, tool, response=response))
    assert g2_pre(x, "p2", 9, G2_CLICK).returncode == 2


def test_g2_e12_the_module_says_not_executed_after_two_answers(tmp_path):
    """An answer with an error, then a PostToolUse without one, at which executed of the
    module says that the call was not executed: two PostToolUse came, one of them without an
    error, so a conflict, with the call in the history; the next payment is held. The way
    on: the operator agrees with the module, resolve --not-executed, and the next payment is
    allowed. A gate that lets the module undo the second PostToolUse fails here."""
    x = g2_mandate(tmp_path, module=G2_SAYS_NO)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    g2_ok(g2_post(x, "p1", 6))
    r = g2_pre(x, "p2", 7)
    assert r.returncode == 2 and "conflict on the call p1" in first(r)
    assert g2_history(x) == [("p1", "pay")]
    g2_ok(g2_resolve(x, "p1", 8, "--not-executed"))
    assert g2_said(g2_pre(x, "p2", 9)) == (0, "")


def test_g2_e12_the_module_says_not_executed_after_a_failure_with_another_input(tmp_path):
    """No answer with an error: a failure with another input, then a PostToolUse without an
    error, and the module says not executed. It says it of one of the two inputs, so a
    conflict, as in stage 26g1."""
    x = g2_mandate(tmp_path, module=G2_SAYS_NO)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_failure(x, "p1", 5, tool_input=G2_BOB))
    g2_ok(g2_post(x, "p1", 6))
    r = g2_pre(x, "p2", 7)
    assert r.returncode == 2 and "conflict on the call p1" in first(r)
    assert g2_history(x) == [("p1", "pay")]


def test_g2_e13_an_answer_with_an_error_then_a_failure_with_another_input(tmp_path):
    """An answer with an error, then a failure with another input: neither says that the call
    was executed. It stays unknown, its input is not known (post_input null), the next
    payment is held, and the answer of the operator decides: --not-executed is taken."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    g2_ok(g2_failure(x, "p1", 6, tool_input=G2_BOB))
    assert g2_said(g2_pre(x, "p2", 7)) == (2, held(G2_UNKNOWN.format("p1", G2_WHY_ERROR)))
    assert x.state()["unknown"]["p1"]["post_input"] is None
    g2_ok(g2_resolve(x, "p1", 8, "--not-executed"))
    assert g2_said(g2_pre(x, "p2", 9)) == (0, "")


def test_g2_e14_two_answers_with_an_error(tmp_path):
    """Two answers with an error say no more than one: the call is still unknown and the
    next payment is held. A gate that takes the second for a call not executed fails here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    for minute in (5, 6):
        g2_ok(g2_post(x, "p1", minute, response=G2_ERROR))
    assert g2_said(g2_pre(x, "p2", 7)) == (2, held(G2_UNKNOWN.format("p1", G2_WHY_ERROR)))
    assert g2_history(x) == []


def test_g2_e15_an_answer_with_an_error_and_a_mark_with_another_input(tmp_path):
    """An answer with an error for pay(2), recorded, and a PostToolUse with the input of
    pay(1) that is not recorded: two inputs for resolve --executed, which gives the history
    no input, and every action is held. A gate whose resolve does not count the input of
    the answer with an error gives the history the input of the mark and fails here."""
    x = g2_mandate(tmp_path, args=True)
    g2_ok(g2_pre(x, "p1", 5, tool_input={"n": 2}))
    g2_ok(g2_post(x, "p1", 5, tool_input={"n": 2}, response=G2_ERROR))
    g2_no_lock(x, g2_post, "p1", 6, tool_input={"n": 1})
    g2_ok(g2_resolve(x, "p1", 7, "--executed", "--at", g1_at(5, 1)))
    assert g2_inputs(x) == [None]
    r = g2_pre(x, "p2", 8, tool_input={"n": 2})
    assert r.returncode == 2 and "has unknown arguments" in r.stderr


@pytest.mark.parametrize("events, said, mandate", [
    pytest.param(((None, G2_ERROR), (None, None)), IN_HISTORY, {},
                 id="an error, then an answer without one"),
    pytest.param(((None, None), (None, G2_ERROR)), IN_HISTORY, {},
                 id="an answer without an error, then one with it"),
    pytest.param(((None, G2_ERROR), (None, G2_ERROR), (None, None)), IN_HISTORY, {},
                 id="two errors, then an answer without one"),
    pytest.param(((None, G2_ERROR), (None, None)), IN_HISTORY, {"outcome": "yes"},
                 id="an error, executed as the module says, then an answer without one"),
    pytest.param(((None, G2_ERROR), (G2_TYPE, None)),
                 f"the late PostToolUse is of another tool, {G2_TYPE}, than PreToolUse", {"mapped": True},
                 id="an error, then an answer without one of another tool")])
def test_g2_e16_two_posttooluse_one_of_them_with_an_error(tmp_path, events, said, mandate):
    """Two PostToolUse of one call, one of them with an error: the call may have run twice.
    It is in the history once, with a conflict whose reason is that of a PostToolUse for a
    call in the history, and every action is held, also an inspection, which no limit holds.
    The ways of the operator are those of stage 26g1: --not-executed is refused, since the
    module took the fact; --executed ends the conflict; then an inspection is allowed and
    the limit holds the next payment. A gate for which a PostToolUse without an error after
    one with an error is no second one records no conflict and fails here."""
    x = g2_mandate(tmp_path, **mandate)
    tool = G2_CLICK if mandate.get("mapped") else PAY
    g2_ok(g2_pre(x, "p1", 5, tool))
    for k, (event_tool, response) in enumerate(events):
        g2_ok(g2_post(x, "p1", 5 + k, event_tool or tool, response=response))
    r = g2_pre(x, "c1", 9, tool if mandate.get("mapped") else INSPECT)
    assert g2_said(r) == (2, held(G2_CONFLICT.format("p1", said)))
    assert g2_history(x) == [("p1", "pay")]
    a = g2_resolve(x, "p1", 10, "--not-executed")
    assert a.returncode == 2 and "the host module took the fact of the call p1" in a.stderr
    assert g2_said(g2_resolve(x, "p1", 11, "--executed", "--at", g1_at(5, 1))) == (0, "")
    assert g2_history(x) == [("p1", "pay")]
    if not mandate.get("mapped"):  # its module gives every call as a payment
        assert g2_said(g2_pre(x, "c2", 12, INSPECT)) == (0, "")
        g2_ok(g2_post(x, "c2", 12, INSPECT))
    assert g2_said(g2_pre(x, "p2", 13, tool)) == BLOCKED_PAY


@pytest.mark.parametrize("outcome", ["not", None], ids=["the module", "the operator"])
def test_g2_e17_a_second_posttooluse_after_the_call_was_said_not_executed(tmp_path, outcome):
    """An answer with an error; the module, or the operator, says that the call was not
    executed; a failure with another input makes it unknown again, by another reason; then
    an answer without an error. A PostToolUse came before this one all the same: a conflict
    with that reason, and an inspection is held too. A gate that knows the second PostToolUse
    by the reason of the record alone, which has changed, fails here."""
    x = g2_mandate(tmp_path, outcome=outcome)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    if outcome is None:
        g2_ok(g2_resolve(x, "p1", 6, "--not-executed"))
    assert list(x.state()["not_executed"]) == ["p1"]
    g2_ok(g2_failure(x, "p1", 7, tool_input=G2_BOB))
    g2_ok(g2_post(x, "p1", 8))
    r = g2_pre(x, "c1", 9, INSPECT)
    assert r.returncode == 2 and "conflict on the call p1: " in first(r) and IN_HISTORY in first(r)
    assert g2_history(x) == [("p1", "pay")]


# executed of the host module: what it answers each time that it is asked, by the letters of
# says (r: it raises, n: not executed, any other: it takes the fact); after them it takes it.
G2_SAYS = '''

def executed(fact, options):
    import os
    p = options["facts"] + ".times"
    n = os.path.getsize(p) if os.path.exists(p) else 0
    with open(p, "a") as f:
        f.write("x")
    k = {says!r}[n:n + 1]
    if k == "r":
        raise RuntimeError("the records cannot be read")
    return {{"outcome": "not_executed", "why": "not there yet"}} if k == "n" else None
'''


@pytest.mark.parametrize("says, between", [
    pytest.param("n", (), id="at the PostToolUse"),
    pytest.param("rn", (("--executed", "--at", "2026-11-13T09:06:01Z"),),
                 id="it raises at the PostToolUse, and says it at resolve --executed"),
    pytest.param("tn", ("post", ("--not-executed",)),
                 id="two PostToolUse, and at resolve --not-executed it agrees")])
def test_g2_e18_the_module_said_not_executed_then_an_answer_with_an_error(tmp_path, says, between):
    """A PostToolUse without an error, and the call recorded as not executed all the same,
    on the word of the host module, at the PostToolUse or at resolve; then an answer with an
    error. As in stage 26g1 a conflict, PostToolUse came for a call recorded as not executed,
    with the call in the history; once the module takes the fact, --not-executed is refused
    and the next payment is held. A gate for which the answer with an error makes such a call
    unknown, so that the operator alone undoes a PostToolUse without an error, fails here."""
    x = g2_mandate(tmp_path, module=G2_SAYS.format(says=says))
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 6))
    for step in between:
        g2_ok(g2_post(x, "p1", 7) if step == "post" else g2_resolve(x, "p1", 8, *step))
    assert list(x.state()["not_executed"]) == ["p1"]
    g2_ok(g2_post(x, "p1", 9, response=G2_ERROR))
    r = g2_pre(x, "p2", 10)
    assert r.returncode == 2 and ("conflict on the call p1: PostToolUse came for a call recorded "
                                  "as not executed") in first(r)
    assert g2_history(x) == [("p1", "pay")]
    r = g2_resolve(x, "p1", 11, "--not-executed")
    assert g2_said(r) == (2, held("the host module took the fact of the call p1: it was executed"))
    assert g2_pre(x, "p2", 12).returncode == 2


@pytest.mark.parametrize("who", ["module", "operator"])
def test_g2_e18_a_second_answer_with_an_error_after_not_executed(tmp_path, who):
    """An answer with an error, the module or the operator says that the call was not
    executed, then a second answer with an error: as in stage 26g1 for a PostToolUse of a
    call recorded as not executed, a conflict, with the call in the history. A gate that
    takes the second answer for the first one leaves the call unknown and fails here."""
    x = g2_mandate(tmp_path, outcome="not" if who == "module" else None)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    if who == "operator":
        g2_ok(g2_resolve(x, "p1", 6, "--not-executed"))
    assert list(x.state()["not_executed"]) == ["p1"]
    g2_ok(g2_post(x, "p1", 7, response=G2_ERROR))
    r = g2_pre(x, "p2", 8)
    assert r.returncode == 2 and "conflict on the call p1: " in first(r)
    assert g2_history(x) == [("p1", "pay")]


@pytest.mark.parametrize("how", ["failure", "time"])
def test_g2_e19_a_call_unknown_before_its_answer_with_an_error(tmp_path, how):
    """The call was unknown already, by the failure of a tool that is not atomic or by the
    time, when the answer with an error came: the PostToolUse without one is its second one
    too, so a conflict, and an inspection is held. A gate that knows the second PostToolUse
    only for a call that was pending at the first fails here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    if how == "failure":
        g2_ok(g2_failure(x, "p1", 5))
    else:
        assert g2_pre(x, "p2", 30).returncode == 2
    assert list(x.state()["unknown"]) == ["p1"]
    g2_ok(g2_post(x, "p1", 31, response=G2_ERROR))
    g2_ok(g2_post(x, "p1", 32))
    assert g2_said(g2_pre(x, "c1", 33, INSPECT)) == (2, held(G2_CONFLICT.format("p1", IN_HISTORY)))
    assert g2_history(x) == [("p1", "pay")]


@pytest.mark.parametrize("who", ["module", "operator"])
@pytest.mark.parametrize("event", ["post", "failure"])
def test_g2_e20_not_executed_after_an_error_then_another_input(tmp_path, who, event):
    """An answer with an error for pay(2); the module or the operator says that the call was
    not executed; then a PostToolUse or a failure with the input of pay(1). Two inputs came,
    as in stage 26g1, whoever said it: held, and once resolved as executed the input of the
    call is not known and every action is held. A gate that drops the input of the answer
    with an error when the call is said not executed gives the history one input, and fails
    here."""
    x = g2_mandate(tmp_path, args=True, outcome="not" if who == "module" else None)
    g2_ok(g2_pre(x, "p1", 5, tool_input={"n": 2}))
    g2_ok(g2_post(x, "p1", 6, tool_input={"n": 2}, response=G2_ERROR))
    if who == "operator":
        g2_ok(g2_resolve(x, "p1", 7, "--not-executed"))
    assert list(x.state()["not_executed"]) == ["p1"]
    g2_ok((g2_post if event == "post" else g2_failure)(x, "p1", 8, tool_input={"n": 1}))
    assert g2_pre(x, "p2", 9, tool_input={"n": 2}).returncode == 2
    g2_ok(g2_resolve(x, "p1", 10, "--executed", "--at", g1_at(8, 1)))
    assert g2_inputs(x) == [None]
    r = g2_pre(x, "p2", 11, tool_input={"n": 2})
    assert r.returncode == 2 and "has unknown arguments" in r.stderr


def test_g2_e21_an_answer_with_an_error_after_the_operator_said_not_executed(tmp_path):
    """The operator resolved the call as not executed, and its answer with an error comes
    after: unknown again, and the next payment is held. A gate that writes only a line of
    the journal for it allows the payment and fails here."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_resolve(x, "p1", 6, "--not-executed"))
    g2_ok(g2_post(x, "p1", 7, response=G2_ERROR))
    assert g2_said(g2_pre(x, "p2", 8)) == (2, held(G2_UNKNOWN.format("p1", G2_WHY_ERROR)))


@pytest.mark.parametrize("how, facts", [(("--executed", "--at", "2026-11-13T09:05:01Z"), ["p1"]),
                                        (("--not-executed",), [])],
                         ids=["--executed", "--not-executed"])
def test_g2_e22_the_fact_of_the_execution_goes_to_the_module_at_resolve(tmp_path, how, facts):
    """The host module gets the fact of the execution once the operator says that the call
    was executed, and not at the answer with an error, nor when he says that it was not."""
    x = g2_mandate(tmp_path)
    g2_ok(g2_pre(x, "p1", 5))
    g2_ok(g2_post(x, "p1", 5, response=G2_ERROR))
    assert x.facts() == []
    g2_ok(g2_resolve(x, "p1", 6, *how))
    assert [f["tool_use_id"] for f in x.facts()] == facts


def test_g2_e23_the_operator_gives_the_input_after_an_answer_with_an_error(tmp_path):
    """Two inputs, that of an answer with an error and that of a PostToolUse that was not
    recorded: as for any unknown call with two inputs, the operator may say which one was
    executed; resolve --executed --input gives the history that input, and its limit counts
    it."""
    x = g2_mandate(tmp_path, args=True)
    g2_ok(g2_pre(x, "p1", 5, tool_input={"n": 2}))
    g2_ok(g2_post(x, "p1", 5, tool_input={"n": 2}, response=G2_ERROR))
    g2_no_lock(x, g2_post, "p1", 6, tool_input={"n": 1})
    (x.tmp / "in.json").write_text(json.dumps({"n": 1}), encoding="utf-8")
    r = g2_resolve(x, "p1", 7, "--executed", "--at", g1_at(6, 1), "--input", str(x.tmp / "in.json"))
    assert r.returncode == 0 and g2_inputs(x) == [{"n": 1}], r.stderr
    assert g2_said(g2_pre(x, "p2", 8, tool_input={"n": 1})) == BLOCKED_PAY
    assert g2_said(g2_pre(x, "p3", 9, tool_input={"n": 2})) == (0, "")
