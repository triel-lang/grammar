"""Tests of the arguments of actions in the TRIEL gate for Claude Code (stage 2.6k;
README.md of this folder, "The configuration" and "One mapping for one mandate"): the
optional key "args" of an entry of "actions" in the configuration of gate.py, read by
the path pre; the mapping of the activation kept for the whole mandate; resolve
--input; and status. The tests came from the study 2.6g of actions with arguments
(research/host26g/REPORT.md on the branch research26g, section 6), which built a
prototype of the key on the gate of the work of stage 2.6e on which it was made; the
tests that stage 2.6k changed say so in their docstrings.

Run from the root of the repository, once the evaluator is built
(evaluator/README.md):

    python3 -m pytest -q hosts/claude-code/test_gate_args.py

As in hosts/claude-code/test_gate.py, each test runs gate.py as Claude Code runs a
hook: a program with the JSON input of the hook on standard input, and the exit
code and the first line of standard error as the result. The host clock is the
argument --now; nothing waits. The specification, the configuration, the answers
of the host and the state of the mandate are in tmp_path.

The test does not skip: without the evaluator it fails.

A test whose name has "args" fails with a gate without the key, which refuses a
configuration with it. The tests named "without_the_key" pass with such a gate too,
and so does the instance "bare" of test_gate_approval_is_per_input.
"""
import json
import os
import subprocess
import sys
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
REPO = HERE.parent.parent
HOST = REPO / "hosts" / "claude-code"
GATE = str(HOST / "gate.py")
sys.path.insert(0, str(REPO / "parser"))
sys.path.insert(0, str(HOST))
from triel_eval import default_evaluator  # noqa: E402

import action_hash  # noqa: E402
import gate  # noqa: E402

ACT = "2026-11-13T09:00:00Z"
TRANSFER, TRANSFER_2, WITHDRAW = "mcp__bank__transfer", "mcp__bank__wire", "mcp__bank__withdraw"
PAY, REFUND, SEND = "mcp__bank__pay", "mcp__bank__refund", "mcp__bank__send"
MANAGED = ("bank", "managed")
AMOUNT = [{"pointer": "/amount", "type": "Integer"}]


def entry(tool, action, args=None):
    a = {"server": "bank", "tool_name": tool, "subject": "agent", "action": action, "atomic": True}
    if args is not None:
        a["args"] = args
    return a


BARE = [entry(TRANSFER, "transfer"), entry(WITHDRAW, "withdraw")]
MAPPED = [entry(TRANSFER, "transfer", AMOUNT), entry(WITHDRAW, "withdraw")]

# A host module whose answers are written by the test, as in test_gate.py.
SCRIPTED = '''
import json


def answers(call, now, factors, options):
    return json.loads(open(options["answers"], encoding="utf-8").read())


def executed(fact, options):
    with open(options["facts"], "a", encoding="utf-8") as f:
        f.write(json.dumps(fact, default=str) + "\\n")
'''

# The specification of Q4 of the study, with the header that the tests of the gate use.
LIMITS = ("agent MUST_NOT transfer(1) WHEN 2 <= to_1;\n  agent MUST_NOT transfer(2) WHEN 1 <= to_2;\n"
          "  agent MUST_NOT withdraw WHEN 2 <= to_1")
COUNTS = ("to_1 := COUNT ON agent transfer(1) WITHIN 1 HOUR,\n"
          "  to_2 := COUNT ON agent transfer(2) WITHIN 1 HOUR")
PLAIN = "agent MUST_NOT transfer WHEN placeholder;\n  agent MUST_NOT withdraw WHEN placeholder"
ONE, TWO = {"name": "transfer", "args": [{"int": 1}]}, {"name": "transfer", "args": [{"int": 2}]}
HELD = "TRIEL gate: held: "
BLOCK = "triel check exit 3: BLOCK: monitor TERM %d blocks the action"
NO_DECISION = "triel check exit 5: NO DECISION: no monitor decides this action"
ACTIVATIONS = {}  # the state after the activation, by everything that makes it


@pytest.fixture(scope="session", autouse=True)
def evaluator():
    exe = default_evaluator()
    assert os.path.isfile(exe) and os.access(exe, os.X_OK), \
        f"no evaluator at {exe}: build it first (evaluator/README.md); this test does not skip"
    return exe


def spec_text(terms, derived=None, factors="placeholder : Boolean METADATA"):
    return ("SPECIFICATION gate_args VERSION 1.0.0\n\nSUBJECTS {\n  owner : PARTY,\n"
            f"  agent : SYSTEM,\n  supplier : PARTY\n}}\n\nTERMS {{\n  {terms}\n}}\n\n"
            f"FACTORS {{\n  {factors}\n}}\n\n" + (f"DERIVED {{\n  {derived}\n}}\n\n" if derived else "")
            + "INVARIANTS {\n  i : SAFETY : ALWAYS(true)\n}\n")


def held(reason):
    return HELD + reason


def first(r):
    return (r.stderr.splitlines() or [""])[0]


class Mandate:
    """A mandate in tmp, with the scripted host module and the gate configured as in
    hosts/claude-code/config.example.json, for a server "bank"."""

    def __init__(self, tmp, terms, derived=None, actions=MAPPED, answers=None, factors=None,
                 module=None, options=None):
        self.tmp = tmp
        tmp.mkdir(parents=True, exist_ok=True)
        self.spec = tmp / "mandate.triel"
        self.specify(terms, derived, factors)
        self.state_dir = tmp / "state"
        if module is None:
            module = tmp / "scripted_host.py"
            module.write_text(SCRIPTED, encoding="utf-8")
            options = {"answers": str(tmp / "answers.json"), "facts": str(tmp / "facts.jsonl")}
            self.answer({"placeholder": False} if answers is None else answers)
        self.config = {
            "repo": str(REPO), "evaluator": default_evaluator(), "spec": str(self.spec),
            "state_dir": str(self.state_dir), "host_module": str(module), "host_options": options,
            "check_timeout_seconds": 60, "pending_timeout_seconds": 600,
            "execution_delay_flag_seconds": 5,
            "managed_servers": [{"name": "bank", "source": "managed"}],
            "allowed_tools": [], "actions": actions}
        self.config_path = tmp / "gate.json"
        self.write_config()

    def specify(self, terms, derived=None, factors=None):
        self.spec.write_text(spec_text(terms, derived, factors or "placeholder : Boolean METADATA"),
                             encoding="utf-8")

    def write_config(self):
        self.config_path.write_text(json.dumps(self.config, indent=1), encoding="utf-8")

    def answer(self, answers):
        (self.tmp / "answers.json").write_text(json.dumps(answers), encoding="utf-8")

    def run(self, args, stdin="", now=None):
        cmd = [sys.executable, "-I", GATE] + args + ["--config", str(self.config_path)]
        if now is not None:
            cmd += ["--now", now]
        return subprocess.run(cmd, input=stdin, capture_output=True, text=True, encoding="utf-8",
                              cwd=self.tmp)

    def activate(self, now=ACT):
        """gate.py activate; the state after an activation with the same specification,
        mapping and answers is copied, not computed again."""
        answers = self.tmp / "answers.json"
        key = (self.spec.read_text(), json.dumps(self.config["actions"]),
               answers.read_text() if answers.exists() else None, now)
        if key in ACTIVATIONS:
            self.state_dir.mkdir(exist_ok=True)
            (self.state_dir / "state.json").write_text(ACTIVATIONS[key])
            self.state_dir.with_name(self.state_dir.name + ".last").mkdir()
            (self.state_dir.with_name(self.state_dir.name + ".last") / "state.json").write_text(ACTIVATIONS[key])
            return
        r = self.run(["activate"], now=now)
        assert r.returncode == 0, r.stderr
        ACTIVATIONS[key] = (self.state_dir / "state.json").read_text()

    def hook(self, command, event, tool, tid, now, tool_input, **extra):
        payload = {"session_id": "s", "transcript_path": "/dev/null", "cwd": str(self.tmp),
                   "permission_mode": "default", "hook_event_name": event, "tool_name": tool,
                   "tool_input": tool_input, "tool_use_id": tid,
                   "mcp_server": {"name": MANAGED[0], "source": MANAGED[1]}}
        payload.update(extra)
        return self.run([command], stdin=json.dumps(payload), now=now)

    def pre(self, tool, tid, now, tool_input):
        r = self.hook("pre", "PreToolUse", tool, tid, now, tool_input)
        if r.returncode == 0:
            assert r.stdout == "" and r.stderr == "", (r.stdout, r.stderr)
        return r.returncode, first(r)

    def post(self, tool, tid, now, tool_input):
        r = self.hook("post", "PostToolUse", tool, tid, now, tool_input,
                      tool_response={"ok": True}, duration_ms=5)
        assert r.returncode == 0, r.stderr

    def call(self, tool, tid, minute, tool_input):
        """A call that the gate allows and that is executed a second later."""
        assert self.pre(tool, tid, f"2026-11-13T09:{minute}:00Z", tool_input) == (0, "")
        self.post(tool, tid, f"2026-11-13T09:{minute}:01Z", tool_input)

    def state(self):
        return json.loads((self.state_dir / "state.json").read_text(encoding="utf-8"))

    def write_state(self, st):
        (self.state_dir / "state.json").write_text(json.dumps(st), encoding="utf-8")

    def log(self):
        p = self.state_dir / "log.jsonl"
        return [json.loads(x) for x in p.read_text().splitlines()] if p.exists() else []

    def acts(self, tid):
        """The actions of the acts of the trace that the gate wrote for the call tid."""
        trace = json.loads((self.state_dir / "traces" / f"{tid}.json").read_text(encoding="utf-8"))
        return [e["event"]["action"] for e in trace["entries"]
                if isinstance(e.get("event"), dict) and e["event"].get("kind") == "act"]


# --- The limits of Q4 through the gate ------------------------------------------------

def test_gate_args_the_limits_count_the_transfers_of_their_own_amount(tmp_path):
    """The specification of Q4 with the amount of a transfer mapped to its argument:
    after two transfers of 1 within the hour the withdrawal and a third transfer of 1 are
    blocked, a transfer of 2 is allowed and the second is blocked by its own limit; an
    hour after the first transfer of 1 the withdrawal is allowed again. A gate that keeps
    the declaration from the library cannot activate this mandate (the next test), and one
    that gives the library the history without its arguments is held at the second call:
    the first is then a record of a declared action with unknown arguments."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    x.activate()
    x.call(TRANSFER, "t1", "10", {"amount": 1, "to": "acme"})
    x.call(TRANSFER, "t2", "20", {"amount": 1, "to": "bob"})
    assert x.pre(WITHDRAW, "t3", "2026-11-13T09:30:00Z", {}) == (2, held(BLOCK % 3))
    assert x.pre(TRANSFER, "t4", "2026-11-13T09:31:00Z", {"amount": 1}) == (2, held(BLOCK % 1))
    x.call(TRANSFER, "t5", "32", {"amount": 2})
    assert x.pre(TRANSFER, "t6", "2026-11-13T09:33:00Z", {"amount": 2}) == (2, held(BLOCK % 2))
    assert x.acts("t5") == [ONE, ONE, TWO]
    assert x.acts("t3") == [ONE, ONE, "withdraw"]
    allowed = [(e["tool_use_id"], e.get("args")) for e in x.log() if e["event"] == "allowed"]
    assert allowed == [("t1", [{"int": 1}]), ("t2", [{"int": 1}]), ("t5", [{"int": 2}])]
    # 10:15: the transfer of 09:10 is older than the hour, to_1 is 1
    assert x.pre(WITHDRAW, "t7", "2026-11-13T10:15:00Z", {}) == (0, "")
    assert "args" not in x.state()["pending"]["t7"] and x.acts("t7") == [ONE, ONE, TWO, "withdraw"]


def test_gate_without_the_key_the_specification_of_the_limits_is_refused_as_before(tmp_path):
    """The same specification and no mapping: the gate writes transfer without
    arguments, so the library refuses the activation (unwritten), as at the base."""
    x = Mandate(tmp_path, LIMITS, COUNTS, actions=BARE)
    r = x.run(["activate"], now=ACT)
    assert r.returncode == 2 and r.stderr.splitlines()[:3] == [
        held("activation refused"),
        "  derived factor to_1: the event agent transfer(1) has arguments, and this library writes "
        "an action without its arguments: the trace never has the event",
        "  derived factor to_2: the event agent transfer(2) has arguments, and this library writes "
        "an action without its arguments: the trace never has the event"]


def test_gate_without_the_key_a_monitor_with_arguments_holds_as_before(tmp_path):
    """Condition (d) of the README of the gate, unchanged without the key: a monitor that
    names the action with arguments does not decide on the action the gate writes."""
    x = Mandate(tmp_path, "agent MUST_NOT transfer WHEN placeholder;\n"
                          "  agent MUST_NOT transfer(1) WHEN placeholder", actions=BARE)
    x.activate()
    assert x.pre(TRANSFER, "t1", "2026-11-13T09:10:00Z", {"amount": 1}) == (
        2, held("monitor TERM 2 did not decide on the action: arguments not matched (its action is "
                "transfer(1))"))


# --- The input of the call -------------------------------------------------------------

@pytest.mark.parametrize("tool_input,reason", [
    ({}, 'argument 1 of agent transfer: the input of the call has no value at the pointer "/amount"'),
    ([1], 'argument 1 of agent transfer: the input of the call has no value at the pointer "/amount"'),
    ({"Amount": 1},
     'argument 1 of agent transfer: the input of the call has no value at the pointer "/amount"'),
    ({"amount": None}, "argument 1 of agent transfer: no value"),
    ({"amount": "1"}, "argument 1 of agent transfer: '1' is not a value of the declared type Integer"),
    ({"amount": True}, "argument 1 of agent transfer: True is not a value of the declared type Integer"),
    ({"amount": [1]}, "argument 1 of agent transfer: [1] is not a value of the declared type Integer"),
    ({"amount": 1.5}, "argument 1 of agent transfer: 1.5 is a float, which is not exact: the host "
                      "gives an int, a Decimal or a decimal string"),
    ({"amount": 1.0}, "argument 1 of agent transfer: 1.0 is a float, which is not exact: the host "
                      "gives an int, a Decimal or a decimal string")])
def test_gate_args_an_input_without_the_argument_or_with_another_type_is_held(tmp_path, tool_input,
                                                                             reason):
    """The input of the call lacks the argument, or has a value that is not of the type of
    the mapping: the call is held with the reason, and nothing is pending. The reason is
    not the answer of a monitor: a gate that reads "1", true or 1.0 as the number 1 gets
    the BLOCK of TERM 1 here, the decision on transfer(1), which the input does not say."""
    x = Mandate(tmp_path, "agent MUST_NOT transfer(1) WHEN placeholder", answers={"placeholder": True})
    x.activate()
    assert x.pre(TRANSFER, "t1", "2026-11-13T09:10:00Z", tool_input) == (2, held(reason))
    assert x.state()["pending"] == {}


TYPES = [entry(PAY, "pay", [{"pointer": "/order/amount", "type": "Decimal"}]),
         entry(REFUND, "refund", [{"pointer": "/notes/0", "type": "String"}]),
         entry(SEND, "send", [{"pointer": "/to", "type": "Name"}, {"pointer": "/a~1b/m~0n", "type": "Boolean"},
                              {"pointer": "/when", "type": "DateTime"}])]
TYPED = ("agent MUST_NOT pay(1.50) WHEN placeholder;\n  agent MUST_NOT pay(2) WHEN placeholder;\n"
         "  agent MUST_NOT refund(\"a b\") WHEN placeholder;\n"
         "  agent MUST_NOT send(supplier, true, DATETIME(\"2026-11-13T12:00:00Z\")) WHEN placeholder")
SENT = {"to": "supplier", "a/b": {"m~n": True}, "when": "2026-11-13T12:00:00Z"}


@pytest.mark.parametrize("tool,tool_input,reason", [
    (PAY, {"order": {"amount": "1.5"}}, BLOCK % 1),
    (PAY, {"order": {"amount": "1.500"}}, BLOCK % 1),
    (PAY, {"order": {"amount": 2}}, BLOCK % 2),
    (PAY, {"order": {"amount": "2.0"}}, BLOCK % 2),
    (PAY, {"order": {"amount": "1.25"}}, NO_DECISION),
    (PAY, {"order": {"amount": "1,5"}},
     "argument 1 of agent pay: '1,5' is not a value of the declared type Decimal"),
    (REFUND, {"notes": ["a b", "c"]}, BLOCK % 3),
    (REFUND, {"notes": ["a  b"]}, NO_DECISION),
    (REFUND, {"notes": []}, 'argument 1 of agent refund: the input of the call has no value at the '
                            'pointer "/notes/0"'),
    (REFUND, {"notes": ["e\u0301"]}, "argument 1 of agent refund: a string that is not in Unicode NFC, "
                                     "and it is never normalised"),
    (SEND, SENT, BLOCK % 4),
    (SEND, dict(SENT, to="owner"), NO_DECISION),
    (SEND, dict(SENT, when="2026-11-13T12:00:01Z"), NO_DECISION),
    (SEND, dict(SENT, to="not a name"), "argument 1 of agent send: 'not a name' is not a name"),
    (SEND, dict(SENT, when="noon"),
     "argument 3 of agent send: 'noon' is not a value of the declared type DateTime")])
def test_gate_args_values_are_typed_by_the_mapping_and_matched_by_value(tmp_path, tool, tool_input,
                                                                       reason):
    """A Decimal given as a decimal string or as an integer, a String, a name, a Boolean
    and a DateTime, read at pointers into nested objects and arrays, with the escapes ~1
    and ~0: the monitor of the same arguments decides (here it blocks: placeholder is
    true), a number being matched by its value; other values have no monitor; a value
    that is not of the type is held. A gate that normalises a string gets NO DECISION in
    the place of the hold of the string that is not in NFC."""
    x = Mandate(tmp_path, TYPED, actions=TYPES, answers={"placeholder": True})
    x.activate()
    assert x.pre(tool, "t1", "2026-11-13T09:10:00Z", tool_input) == (2, held(reason))


# --- The configuration -----------------------------------------------------------------

LIST = "args is a list, not empty, of objects with the keys pointer, type"


@pytest.mark.parametrize("actions,reason", [
    ([entry(TRANSFER, "transfer", {"pointer": "/amount", "type": "Integer"})], f"{TRANSFER}: {LIST}"),
    ([entry(TRANSFER, "transfer", [])], f"{TRANSFER}: {LIST}"),
    ([entry(TRANSFER, "transfer", [{"pointer": "/amount"}])], f"{TRANSFER}: {LIST}"),
    ([entry(TRANSFER, "transfer", [{"pointer": "/amount", "type": "Integer", "optional": True}])],
     f"{TRANSFER}: {LIST}"),
    ([entry(TRANSFER, "transfer", [{"pointer": "/amount", "type": "Number"}])],
     f"{TRANSFER}: args, argument 1: the type 'Number' is not one of Integer, Decimal, String, Boolean, "
     "DateTime, Name"),
    ([entry(TRANSFER, "transfer", AMOUNT + [{"pointer": "to", "type": "Name"}])],
     f"{TRANSFER}: args, argument 2: the pointer 'to' is not a JSON Pointer (RFC 6901)"),
    ([entry(TRANSFER, "transfer", [{"pointer": "/a~2", "type": "Integer"}])],
     f"{TRANSFER}: args, argument 1: the pointer '/a~2' is not a JSON Pointer (RFC 6901)"),
    ([entry(TRANSFER, "transfer", [{"pointer": 0, "type": "Integer"}])],
     f"{TRANSFER}: args, argument 1: the pointer 0 is not a JSON Pointer (RFC 6901)"),
    ([entry(TRANSFER, "transfer", AMOUNT),
      entry(TRANSFER_2, "transfer", [{"pointer": "/sum", "type": "Decimal"}])],
     f"{TRANSFER} and {TRANSFER_2} map agent transfer with other arguments, transfer(Integer) and "
     "transfer(Decimal): one action has one declaration"),
    ([entry(TRANSFER, "transfer", AMOUNT), entry(TRANSFER_2, "transfer")],
     f"{TRANSFER} and {TRANSFER_2} map agent transfer with other arguments, transfer(Integer) and "
     "transfer: one action has one declaration")])
def test_gate_args_a_mapping_that_cannot_be_read_is_refused_with_the_configuration(tmp_path, actions,
                                                                                 reason):
    """The key args is a list, not empty, of {"pointer", "type"}; the pointer is a JSON
    Pointer and the type one of the six; and the tools that map one action give it the
    same types. Anything else is refused when the configuration is read, so every call is
    held, before the gate reads the state of the mandate."""
    x = Mandate(tmp_path, LIMITS, COUNTS, actions=actions)
    assert x.pre(TRANSFER, "t1", "2026-11-13T09:10:00Z", {"amount": 1}) == (
        2, held("configuration: actions: " + reason))
    assert gate.config_errors(x.config) == ["actions: " + reason]


def test_gate_without_the_key_the_configuration_is_checked_as_before():
    """config.example.json is accepted as it is, and an entry of actions with an unknown
    key is refused with the words of the base."""
    cfg = json.loads((HOST / "config.example.json").read_text(encoding="utf-8"))
    assert gate.config_errors(cfg) == []
    assert all("args" not in a for a in cfg["actions"])
    cfg["actions"][0]["arguments"] = [{"pointer": "/amount", "type": "Integer"}]
    assert gate.config_errors(cfg) == [
        "actions: a list of objects with the keys server, tool_name, subject, action, atomic"]


def test_gate_args_two_tools_map_one_action_by_their_own_pointers(tmp_path):
    """Two tools of one action, each with its own pointer and the same type: one
    declaration, and the history is read by the pointer of the tool of each record. A
    gate that reads every record by the pointer of the call being decided holds the
    second call (unknown arguments)."""
    actions = MAPPED + [entry(TRANSFER_2, "transfer", [{"pointer": "/wire/sum", "type": "Integer"}])]
    x = Mandate(tmp_path, LIMITS, COUNTS, actions=actions)
    x.activate()
    x.call(TRANSFER, "t1", "10", {"amount": 1})
    x.call(TRANSFER_2, "t2", "20", {"wire": {"sum": 1}})
    assert x.pre(TRANSFER, "t3", "2026-11-13T09:30:00Z", {"amount": 1}) == (2, held(BLOCK % 1))
    assert x.acts("t3") == [ONE, ONE, ONE]


# --- The specification against the mapping ----------------------------------------------

def test_gate_args_a_specification_that_names_the_mapped_action_otherwise_is_refused(tmp_path):
    """The specification prohibits the mapped action bare: the activation is refused with
    the reason of the library. Changed during a mandate to prohibit transfer("1"), a
    string where the mapping gives an Integer, it holds every call, the withdrawal too:
    the prohibition would never apply to an action of this gate, and no call tells. A
    gate that keeps the declaration from the library activates the first specification."""
    x = Mandate(tmp_path, PLAIN)
    r = x.run(["activate"], now=ACT)
    assert r.returncode == 2 and r.stderr.splitlines()[:2] == [
        held("activation refused"),
        "  TERM 1: the prohibition of agent transfer is not of the action that the host declares, "
        "agent transfer(Integer): it has no arguments; the host never writes it, so the prohibition "
        "would never apply"]
    assert not (x.state_dir / "state.json").exists()
    x.specify("agent MUST_NOT transfer(1) WHEN placeholder;\n  agent MUST_NOT withdraw WHEN placeholder")
    x.activate()
    assert x.pre(WITHDRAW, "t1", "2026-11-13T09:10:00Z", {}) == (0, "")
    x.post(WITHDRAW, "t1", "2026-11-13T09:10:01Z", {})
    x.specify("agent MUST_NOT transfer(\"1\") WHEN placeholder;\n  agent MUST_NOT withdraw WHEN placeholder")
    reason = held("TERM 1: the prohibition of agent transfer(\"1\") is not of the action that the host "
                  "declares, agent transfer(Integer): its argument 1 is not an Integer; the host never "
                  "writes it, so the prohibition would never apply")
    assert x.pre(WITHDRAW, "t2", "2026-11-13T09:20:00Z", {}) == (2, reason)
    assert x.pre(TRANSFER, "t3", "2026-11-13T09:21:00Z", {"amount": 1}) == (2, reason)


# --- The history ------------------------------------------------------------------------

def before_the_mapping(tmp_path, tool_input):
    """A mandate whose specification names transfer bare and whose gate maps no
    argument, with two transfers executed; then the operator gives the specification
    of the limits and maps the amount (a mapping that differs from that of the
    activation of the mandate)."""
    x = Mandate(tmp_path, PLAIN, actions=BARE)
    x.activate()
    x.call(TRANSFER, "t1", "10", tool_input)
    x.call(TRANSFER, "t2", "20", {"amount": 1})
    assert x.acts("t2") == ["transfer", "transfer"]
    x.specify(LIMITS, COUNTS)
    x.config["actions"] = MAPPED
    x.write_config()
    return x


def test_gate_args_a_mapping_added_during_a_mandate_reads_the_history_by_the_inputs_of_its_calls(
        tmp_path):
    """The name is the study's, whose prototype read a mapping added during a mandate at
    the next call. stage 2.6k: by decision 7 of the stage one mapping holds for one
    mandate, so the test now shows that a mapping added during a mandate holds every
    call of a mapped tool, with a reason that names the first entry that differs, while
    the history keeps the input of each executed call and no arguments of its own; that
    the mapping put back lets the calls go on; and that a new mandate activated with the
    mapping reads the history by the inputs of its calls (two transfers of 1 are read as
    transfer(1) and the limit counts them)."""
    x = before_the_mapping(tmp_path, {"amount": 1})
    assert [("args" in r, r["tool_input"]) for r in x.state()["history"]] == [
        (False, {"amount": 1}), (False, {"amount": 1})]
    assert x.pre(WITHDRAW, "t3", "2026-11-13T09:30:00Z", {}) == (2, held(gate.mapping_reason(TRANSFER)))
    assert x.pre(TRANSFER, "t4", "2026-11-13T09:31:00Z", {"amount": 1}) == (2, held(gate.mapping_reason(TRANSFER)))
    x.specify(PLAIN)
    x.config["actions"] = BARE
    x.write_config()
    assert x.pre(WITHDRAW, "t5", "2026-11-13T09:32:00Z", {}) == (0, "")
    x.post(WITHDRAW, "t5", "2026-11-13T09:32:01Z", {})
    # a new mandate with the mapping from its activation
    y = Mandate(tmp_path / "new", LIMITS, COUNTS)
    y.activate()
    y.call(TRANSFER, "t1", "10", {"amount": 1})
    y.call(TRANSFER, "t2", "20", {"amount": 1})
    assert [("args" in r, r["tool_input"]) for r in y.state()["history"]] == [
        (False, {"amount": 1}), (False, {"amount": 1})]
    assert y.pre(WITHDRAW, "t3", "2026-11-13T09:30:00Z", {}) == (2, held(BLOCK % 3))
    assert y.acts("t3") == [ONE, ONE, "withdraw"]


@pytest.mark.parametrize("tool_input,why", [
    ({"to": "acme"}, 'its input has no value at the pointer "/amount"'),
    (None, "its input is not known"),
    ({"amount": "1"}, "argument 1 of agent transfer: '1' is not a value of the declared type Integer")])
def test_gate_args_a_call_of_the_history_with_unknown_arguments_holds_every_action(tmp_path, tool_input,
                                                                                  why):
    """A call of the mapped action is in the history with an input that does not give
    its arguments: one without the amount, one that is null (as resolve --executed
    leaves it for a call known only by a mark without its input), one whose amount is
    of another type. Its arguments are unknown, which is not "no arguments": every
    action is held, for as long as the record is in the history. A gate that leaves
    such a record out of the trace allows the withdrawal: the limit does not count it.

    The name is the study's. stage 2.6k: the study put the record into the history under
    a mapping added during the mandate, which decision 7 of the stage holds (one mapping
    for one mandate). The test now shows the same under one mapping: a mandate activated
    with the mapping; a transfer of 1 allowed and its PostToolUse with another input,
    then resolve --executed, which gives the history the input of PostToolUse; or a
    PostToolUse of a call the gate did not decide whose input the gate cannot write (its
    mark has the input null), then resolve --executed without --input."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    x.activate()
    if tool_input is None:
        r = x.hook("post", "PostToolUse", TRANSFER, "t1", "2026-11-13T09:10:01Z",
                   {"amount": 1, "x": float("nan")}, tool_response={"ok": True}, duration_ms=5)
        assert r.returncode == 2, r.stderr
    else:
        assert x.pre(TRANSFER, "t1", "2026-11-13T09:10:00Z", {"amount": 1}) == (0, "")
        x.post(TRANSFER, "t1", "2026-11-13T09:10:01Z", tool_input)
    r = x.run(["resolve", "t1", "--executed", "--at", "2026-11-13T09:10:01Z"], now="2026-11-13T09:11:00Z")
    assert r.returncode == 0, r.stderr
    assert [h["tool_input"] for h in x.state()["history"]] == [tool_input]
    reason = held(f"the call t1 in the history (agent transfer) has unknown arguments: {why}; every "
                  "action is held")
    assert x.pre(WITHDRAW, "t3", "2026-11-13T09:30:00Z", {}) == (2, reason)
    assert x.pre(TRANSFER, "t4", "2026-11-13T09:31:00Z", {"amount": 2}) == (2, reason)


@pytest.mark.parametrize("post_at,reason,executed_at", [
    ("2026-11-13T09:10:01Z",
     "the outcome of the call t1 is unknown (the input of PostToolUse differs from the input of "
     "PreToolUse); every action is held until the operator runs gate.py resolve t1",
     "2026-11-13T09:10:01Z"),
    ("2026-11-13T09:25:00Z",
     "conflict on the call t1: the late PostToolUse has another input than PreToolUse; every action "
     "is held until the operator runs gate.py resolve t1",
     "2026-11-13T09:24:59Z")], ids=["at_once", "late"])
def test_gate_args_a_call_executed_with_another_input_has_the_arguments_of_its_execution(
        tmp_path, post_at, reason, executed_at):
    """PostToolUse reports another input than the one that was decided: at once, so that
    the outcome of the call is unknown, or late, after the gate gave the call up as unknown
    (pending_timeout_seconds), so that it is a conflict. Either way every action is held
    until the operator resolves the call, as at the base, and the history then has the
    input of PostToolUse. The trace has the action that was executed, transfer(2), not the
    one that was allowed, transfer(1): the limit of transfer(2) counts it and the limit of
    transfer(1) does not."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    x.activate()
    assert x.pre(TRANSFER, "t1", "2026-11-13T09:10:00Z", {"amount": 1}) == (0, "")
    x.post(TRANSFER, "t1", post_at, {"amount": 2})
    assert x.pre(WITHDRAW, "t2", "2026-11-13T09:26:00Z", {}) == (2, held(reason))
    r = x.run(["resolve", "t1", "--executed", "--at", executed_at], now="2026-11-13T09:27:00Z")
    assert r.returncode == 0, r.stderr
    assert x.state()["history"][0]["tool_input"] == {"amount": 2}
    assert x.pre(TRANSFER, "t3", "2026-11-13T09:30:00Z", {"amount": 2}) == (2, held(BLOCK % 2))
    assert x.acts("t3") == [TWO, TWO]
    x.call(TRANSFER, "t4", "31", {"amount": 1})
    assert x.acts("t4") == [TWO, ONE]


def remap(x, pointer, type_):
    """The operator changes the mapping of the amount; the specification stays."""
    x.config["actions"] = [entry(TRANSFER, "transfer", [{"pointer": pointer, "type": type_}]),
                           entry(WITHDRAW, "withdraw")]
    x.write_config()


def test_gate_args_a_pointer_changed_during_a_mandate_reads_the_history_again(tmp_path):
    """The name is the study's: its prototype read the history again by a new pointer, so
    that whoever changed the mapping changed what the past calls are read as (the call
    executed as transfer(1) became transfer(2)). stage 2.6k: by decision 7 of the stage
    the mapping of the activation holds for the whole mandate, so the test now shows that
    a pointer changed during a mandate holds every call of a mapped tool, with a reason
    that names the entry of transfer, and that the history is never read by the new
    pointer: with the pointer put back the call is still transfer(1)."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    x.activate()
    x.call(TRANSFER, "t1", "10", {"amount": 1, "sum": 2})
    assert x.acts("t1") == [ONE]
    remap(x, "/sum", "Integer")
    reason = held(gate.mapping_reason(TRANSFER))
    assert x.pre(TRANSFER, "t2", "2026-11-13T09:20:00Z", {"amount": 1, "sum": 2}) == (2, reason)
    assert x.pre(WITHDRAW, "t3", "2026-11-13T09:21:00Z", {}) == (2, reason)
    assert not (x.state_dir / "traces" / "t2.json").exists()
    remap(x, "/amount", "Integer")
    assert x.pre(TRANSFER, "t4", "2026-11-13T09:22:00Z", {"amount": 2, "sum": 1}) == (0, "")
    assert x.acts("t4") == [ONE, TWO]


def test_gate_args_a_type_changed_during_a_mandate_reads_the_specification_again(tmp_path):
    """The name is the study's: its prototype read the specification again against the
    new declaration, which then held every action by TERM 1 (transfer(1) where the
    amount is a String). stage 2.6k: by decision 7 of the stage the test now shows that a
    type changed during a mandate holds every call of a mapped tool before the
    specification is read, with a reason on the mapping that names the entry of
    transfer; with the type put back the withdrawal goes on. The cache of the
    specification still depends on the declaration (spec_info): the activation reads the
    specification with the declaration of its mapping."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    x.activate()
    x.call(WITHDRAW, "t1", "10", {})
    remap(x, "/amount", "String")
    reason = held(gate.mapping_reason(TRANSFER))
    assert x.pre(WITHDRAW, "t2", "2026-11-13T09:20:00Z", {}) == (2, reason)
    assert x.pre(TRANSFER, "t3", "2026-11-13T09:21:00Z", {"amount": "1"}) == (2, reason)
    remap(x, "/amount", "Integer")
    assert x.pre(WITHDRAW, "t4", "2026-11-13T09:22:00Z", {}) == (0, "")
    y = Mandate(tmp_path / "string", LIMITS, COUNTS)
    remap(y, "/amount", "String")
    r = y.run(["activate"], now=ACT)
    assert r.returncode == 2 and r.stderr.splitlines()[:2] == [
        held("activation refused"),
        "  TERM 1: the prohibition of agent transfer(1) is not of the action that the host declares, "
        "agent transfer(String): its argument 1 is not a String; the host never writes it, so the "
        "prohibition would never apply"]


# --- The approval -----------------------------------------------------------------------

HASHING = {"over": "tool_and_input", "encoding": "hex", "nfc": "require"}
APPROVAL_FACTORS = ("call_approved : Boolean METADATA,\n  approval_age : Integer METADATA,\n"
                    "  approval_revoked : Boolean METADATA,\n  day_total : Decimal METADATA,\n"
                    "  payee_listed : Boolean METADATA")


@pytest.mark.parametrize("terms,actions", [
    ("agent MUST_NOT transfer WHEN NOT call_approved", BARE),
    ("agent MUST_NOT transfer(1) WHEN NOT call_approved;\n"
     "  agent MUST_NOT transfer(2) WHEN NOT call_approved", MAPPED)], ids=["bare", "mapped"])
def test_gate_approval_is_per_input(tmp_path, terms, actions):
    """The owner approves one call by the digest of its input (action_hash.py, chosen by
    the host module host_example.py): the input of transfer(1). A call with the input of
    transfer(2) is not approved by it, nor is a call of transfer(1) with one more field;
    the call with the approved input is. The instance "bare" has no mapping and passes
    with the gate of the base too: the approval is by the input, whatever the action is
    written as."""
    options = {k: str(tmp_path / f"{k}.json") for k in ("data_file", "ledger_file", "executions_file")}
    options.update(approvals_file=str(tmp_path / "approvals.jsonl"), action_hash=HASHING,
                   approval_factors={"approved": "call_approved", "age": "approval_age",
                                     "revoked": "approval_revoked"},
                   payment={"tool": PAY, "fields": ["to", "amount"], "day_total": "day_total",
                            "payee_listed": "payee_listed"})
    Path(options["data_file"]).write_text(json.dumps({"values": {}, "payees": []}), encoding="utf-8")
    digest = action_hash.action_hash(TRANSFER, {"amount": 1}, action_hash.options(dict(HASHING)))
    Path(options["approvals_file"]).write_text(json.dumps(
        {"type": "approval", "id": "A1", "tool": TRANSFER, "action_hash": digest,
         "granted": "2026-11-13T09:05:00Z"}) + "\n", encoding="utf-8")
    x = Mandate(tmp_path, terms, actions=actions, factors=APPROVAL_FACTORS,
                module=HOST / "host_example.py", options=options)
    r = x.run(["activate"], now=ACT)
    assert r.returncode == 0, r.stderr
    other = 2 if actions is MAPPED else 1  # the monitor of transfer(2), or the one monitor
    assert x.pre(TRANSFER, "t1", "2026-11-13T09:10:00Z", {"amount": 2}) == (2, held(BLOCK % other))
    assert x.pre(TRANSFER, "t2", "2026-11-13T09:11:00Z", {"amount": 1, "memo": "x"}) == (
        2, held(BLOCK % 1))
    assert x.pre(TRANSFER, "t3", "2026-11-13T09:12:00Z", {"amount": 1}) == (0, "")


# --- Stage 2.6k: one mapping for one mandate, resolve --input, status --------------------------

AUDIT = "mcp__bank__audit"


def written_out(actions):
    return [{"server": a["server"], "tool_name": a["tool_name"], "subject": a["subject"],
             "action": a["action"], "args": a.get("args")} for a in actions]


@pytest.mark.parametrize("actions,differs", [
    ([entry(TRANSFER, "transfer", AMOUNT), entry(WITHDRAW, "withdraw", [{"pointer": "/x", "type": "Integer"}])],
     WITHDRAW),
    ([entry(TRANSFER, "transfer", [{"pointer": "/sum", "type": "Integer"}]), entry(WITHDRAW, "withdraw")],
     TRANSFER),
    ([entry(TRANSFER, "transfer", [{"pointer": "/amount", "type": "Decimal"}]), entry(WITHDRAW, "withdraw")],
     TRANSFER),
    (BARE, TRANSFER),
    (MAPPED + [entry(AUDIT, "audit")], AUDIT),
    ([entry(TRANSFER, "transfer", AMOUNT)], WITHDRAW),
    ([entry(WITHDRAW, "withdraw"), entry(TRANSFER, "transfer", AMOUNT, )], None),
    ([dict(entry(TRANSFER, "transfer", AMOUNT), atomic=False), entry(WITHDRAW, "withdraw")], None),
], ids=["args added", "pointer changed", "type changed", "args removed", "an entry added", "an entry removed",
        "the same entries in another order", "atomic changed"])
def test_gate_args_one_mapping_for_one_mandate(tmp_path, actions, differs):
    """Decision 7 of the stage: activate keeps in state.json the mapping written out (one
    object for each entry of actions, with server, tool_name, subject, action and args,
    null without it); every call of a mapped tool compares the configuration with it, and
    while they differ every such call is held before the specification is read, with a
    first line that says so and names the first entry that differs, by its tool name (the
    entries of the configuration in its order, then those of the activation that it does
    not have); the journal has the reason. atomic is not part of the mapping, nor is the
    order of the entries. A tool whose entry was removed is not mapped, and its call is
    held as at the base. The mapping put back, the calls go on."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    x.activate()
    assert x.state()["mapping"] == written_out(MAPPED)
    x.call(TRANSFER, "t1", "10", {"amount": 1, "sum": 2, "x": 1})
    x.config["actions"] = actions
    x.write_config()
    mapped = {a["tool_name"] for a in actions}
    tool = WITHDRAW if WITHDRAW in mapped else TRANSFER
    got = x.pre(tool, "w1", "2026-11-13T09:20:00Z", {"x": 1, "amount": 1, "sum": 2})
    if differs is None:
        assert got == (0, "")
        return
    reason = gate.mapping_reason(differs)
    assert got == (2, held(reason)) and differs in reason and "mapping" in reason
    assert x.log()[-1] == {"at": x.log()[-1]["at"], "event": "held", "tool_use_id": "w1", "tool_name": tool,
                           "reasons": [reason]}
    if TRANSFER in mapped:
        assert x.pre(TRANSFER, "w2", "2026-11-13T09:21:00Z", {"amount": 1, "sum": 2}) == (2, held(reason))
    if WITHDRAW not in mapped:
        assert x.pre(WITHDRAW, "w2", "2026-11-13T09:21:00Z", {}) == (
            2, held(f"tool not mapped to an action: {WITHDRAW} of the managed server bank"))
    assert x.state()["pending"] == {} and x.state()["mapping"] == written_out(MAPPED)
    x.config["actions"] = MAPPED
    x.write_config()
    assert x.pre(WITHDRAW, "w3", "2026-11-13T09:22:00Z", {}) == (0, "")


def test_gate_args_one_mapping_for_one_mandate_and_the_state_of_the_base(tmp_path):
    """A state that gate.py wrote before it kept the mapping (the keys of the base, no
    mapping) is read as the mapping of the configuration with every args removed: a
    configuration without args goes on, one with args holds every call of a mapped tool,
    naming the first entry with args. A state whose mapping is not a list of the entries
    written out is not a state of the gate."""
    x = Mandate(tmp_path, "agent MUST_NOT transfer WHEN placeholder;\n  agent MUST_NOT withdraw WHEN placeholder",
                actions=BARE)
    x.activate()
    st = x.state()
    assert st.pop("mapping") == written_out(BARE)
    x.write_state(st)
    assert x.pre(WITHDRAW, "w1", "2026-11-13T09:10:00Z", {}) == (0, "")
    x.post(WITHDRAW, "w1", "2026-11-13T09:10:01Z", {})
    assert "mapping" not in x.state()
    x.config["actions"] = MAPPED
    x.write_config()
    assert x.pre(WITHDRAW, "w2", "2026-11-13T09:20:00Z", {}) == (2, held(gate.mapping_reason(TRANSFER)))
    st = x.state()
    st["mapping"] = [{"server": "bank", "tool_name": TRANSFER}]
    x.write_state(st)
    assert x.pre(WITHDRAW, "w3", "2026-11-13T09:21:00Z", {})[1].startswith(
        held(f"the state {x.state_dir / 'state.json'} is not a state of the gate"))


def test_gate_args_resolve_input(tmp_path):
    """resolve ID --executed --at TIME --input FILE: for a call that resolve --executed
    would give the history with the input null (here a call known only by a mark of its
    PostToolUse, whose input the gate cannot write), the history gets the input of the
    file, and the journal has a line with it; the limit then counts the call as
    transfer(1). For a call whose input the gate has (a pending call; a call in the
    history), --input is refused, and nothing changes but the journal. --input goes with
    --executed only."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    x.activate()
    x.call(TRANSFER, "t1", "10", {"amount": 1})
    r = x.hook("post", "PostToolUse", TRANSFER, "t2", "2026-11-13T09:20:01Z", {"amount": 1, "x": float("nan")},
               tool_response={"ok": True}, duration_ms=5)
    assert r.returncode == 2, r.stderr
    f = tmp_path / "input.json"
    f.write_text(json.dumps({"amount": 1}), encoding="utf-8")
    bad = tmp_path / "bad.json"
    bad.write_text("[1]", encoding="utf-8")
    for args, reason in ((["--not-executed", "--input", str(f)], "--input FILE goes with --executed, and only with it"),
                         (["--executed", "--at", "2026-11-13T09:20:01Z", "--input", str(bad)],
                          f"--input: {bad} is not a JSON object, as the input of a tool is")):
        r = x.run(["resolve", "t2"] + args, now="2026-11-13T09:21:00Z")
        assert (r.returncode, first(r)) == (2, held(reason))
    n = len(x.log())
    r = x.run(["resolve", "t2", "--executed", "--at", "2026-11-13T09:20:01Z", "--input", str(f)],
              now="2026-11-13T09:21:00Z")
    assert r.returncode == 0, r.stderr
    assert [h["tool_input"] for h in x.state()["history"]] == [{"amount": 1}, {"amount": 1}]
    assert {"event": "input given by the operator", "tool_use_id": "t2", "tool_input": {"amount": 1}} in [
        {k: v for k, v in e.items() if k != "at"} for e in x.log()[n:]]
    assert x.pre(WITHDRAW, "t3", "2026-11-13T09:30:00Z", {}) == (2, held(BLOCK % 3))
    assert x.acts("t3") == [ONE, ONE, "withdraw"]
    # the gate has the input of a pending call, and of a call in the history
    assert x.pre(TRANSFER, "t5", "2026-11-13T09:32:00Z", {"amount": 2}) == (0, "")
    for tid, reason in (("t5", "the gate has the input of the call t5; --input FILE is only for a call "
                               "whose input it does not have, which resolve --executed would give the "
                               "history as null"),
                        ("t1", "no pending or unknown call t1")):  # as at the base, with --input or not
        before = (x.state_dir / "state.json").read_bytes()
        r = x.run(["resolve", tid, "--executed", "--at", "2026-11-13T09:32:01Z", "--input", str(f)],
                  now="2026-11-13T09:33:00Z")
        assert (r.returncode, first(r)) == (2, held(reason))
        assert (x.state_dir / "state.json").read_bytes() == before


def test_gate_args_status_shows_the_mapping(tmp_path):
    """status adds, when there is a state, mapping (the mapping of the activation, as the
    state keeps it) and mapping_same (whether the configuration has the same); without
    a state it shows what it showed before."""
    x = Mandate(tmp_path, LIMITS, COUNTS)
    r = x.run(["status"], now=ACT)
    assert json.loads(r.stdout) == {"activation": None, "unrecorded": []}
    x.activate()
    st = json.loads(x.run(["status"], now="2026-11-13T09:01:00Z").stdout)
    assert st["mapping"] == written_out(MAPPED) and st["mapping_same"] is True
    remap(x, "/sum", "Integer")
    st = json.loads(x.run(["status"], now="2026-11-13T09:01:00Z").stdout)
    assert st["mapping"] == written_out(MAPPED) and st["mapping_same"] is False
    x.config["actions"] = list(reversed(MAPPED))
    x.write_config()
    assert json.loads(x.run(["status"], now="2026-11-13T09:01:00Z").stdout)["mapping_same"] is True
