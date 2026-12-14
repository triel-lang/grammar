"""Tests of the example hosts/claude-code/desktop (README.md of this folder): the fake desktop
(desktop_server.py), the host module (screen_host.py) with the mapping of design B
that the gate asks of it (mapped), the three configurations and the cases.

Run from the root of the repository, once the evaluator is built:

    TRIEL_EVALUATOR=$PWD/evaluator/triel-eval python3 -m pytest -q hosts/claude-code/desktop

Nothing waits and nothing reads the clock of the system: the server takes its
clock from clock.txt, the gate from --now, the library from the test. The files
of a test are in tmp_path. The tests do not skip: without the evaluator those
that decide fail.

Most docstrings end with what a host module, a server or the gate would have
to do wrong for the test to fail.
"""
import contextlib
import copy
import io
import json
import subprocess
import sys
from decimal import Decimal
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
sys.path.insert(0, str(REPO / "parser"))
sys.path.insert(0, str(REPO / "hosts" / "claude-code"))
sys.path.insert(0, str(HERE))

import triel  # noqa: E402
import triel_host  # noqa: E402
from triel_eval import default_evaluator  # noqa: E402
from triel_to_core import monitored_actions, translate  # noqa: E402

import gate  # noqa: E402

import desktop_server as ds  # noqa: E402
import screen_host as sh  # noqa: E402

START = "2026-12-11T10:00:00Z"
T5 = "2026-12-11T10:00:05Z"
OWNER = {"payees": ["acme-ltd", "globex"], "daily_limit": "100.00", "budget_limit": "500.00"}
PAY1 = {"effect": "pay", "invoice": "INV-1", "payee": "acme-ltd", "amount": "40.00"}
PAY2 = {"effect": "pay", "invoice": "INV-2", "payee": "globex", "amount": "70.00"}
PAY3 = {"effect": "pay", "invoice": "INV-3", "payee": "initech", "amount": "10.00"}
NNR = triel_host.NO_NEW_READING
MANAGED = {"name": "desktop", "source": "managed"}
CONFIGS = {"A": "config_a.json", "B": "config.json", "C": "config_c.json",
           "BC": "config_bc.json"}
PREFIX = "TRIEL gate: held: "


# --- A desk, the options of the host module, a call ---------------------------------

def new_desk(tmp_path, setup=None, stamp=START):
    """A desk in tmp_path whose screen has the stamp."""
    desk = ds.Desk(tmp_path / "desk")
    desk.dir.mkdir(parents=True, exist_ok=True)
    desk.set_clock(stamp)
    st = ds.initial_state()
    if setup:
        setup(st)
    desk.new(st)
    return desk


def options(tmp_path, desk, design="B", **more):
    host = tmp_path / "host"
    host.mkdir(exist_ok=True)
    (host / "owner.json").write_text(json.dumps(OWNER), encoding="utf-8")
    if not (host / "approvals.jsonl").exists():
        (host / "approvals.jsonl").write_text("", encoding="utf-8")
    out = {"design": design, "server": "desktop", "screen_file": str(desk.screen),
           "records_file": str(desk.records), "owner_file": str(host / "owner.json"),
           "approvals_file": str(host / "approvals.jsonl"),
           "ledger_file": str(host / "ledger.json"), "views_dir": str(host / "views")}
    out.update(more)
    if not Path(out["ledger_file"]).exists():
        sh.answers(None, START, {}, out)  # the activation creates the ledger (F2)
    return out


def approve(opts, ident, effect, granted):
    with open(opts["approvals_file"], "a", encoding="utf-8") as f:
        f.write(json.dumps({"type": "approval", "id": ident, "effect": effect,
                            "granted": granted}) + "\n")


def revoke(opts, ident, time):
    with open(opts["approvals_file"], "a", encoding="utf-8") as f:
        f.write(json.dumps({"type": "revocation", "id": ident, "time": time}) + "\n")


def spent(opts, effect, time, tid="earlier"):
    """The ledger of the module with one payment that was executed, and the
    reference prices that the activation wrote."""
    path = Path(opts["ledger_file"])
    reference = json.loads(path.read_text(encoding="utf-8"))["reference"]
    path.write_text(json.dumps(
        {"decided": {}, "executed": {tid: {"effect": effect, "time": time}}, "spent": {},
         "reference": reference}), encoding="utf-8")


def config(design):
    return json.loads((HERE / CONFIGS[design]).read_text(encoding="utf-8"))


def action_of(design, tool_name):
    """The action that the configuration of the design maps the tool to, or None."""
    return next((a["action"] for a in config(design)["actions"] if a["tool_name"] == tool_name),
                None)


def mcall(name, inp, tid="t1", server="desktop"):
    """The call that the gate gives mapped: as the hook gave it."""
    return {"tool_use_id": tid, "tool_name": name, "tool_input": inp,
            "mcp_server": {"name": server, "source": "managed"}}


def view_of(desk):
    """The screen that the server wrote, without its stamp and its seq."""
    return {k: v for k, v in json.loads(desk.screen.read_text()).items() if k not in ("stamp", "seq")}


def call_of(design, tool, inp, opts, tid="t1"):
    """The call as the gate gives it to answers: the call of the agent, and for
    design B the mapping of mapped under the key mapped, its action that of the
    mapped tool. None when the configuration of the design does not map the
    tool."""
    server = "effects" if design == "C" else "desktop"
    name = f"mcp__{server}__{tool}"
    m = sh.mapped(mcall(name, inp, tid, server), opts) if design == "B" else None
    action = action_of(design, m["tool_name"] if m else name)
    if action is None:
        return None
    call = {"tool_use_id": tid, "tool_name": name, "tool_input": inp, "subject": "agent",
            "action": action, "mcp_server": {"name": server, "source": "managed"}}
    if m is not None:
        call["mapped"] = m
    return call


def factors_of(spec):
    return triel_host.spec_factors((HERE / "specs" / spec).read_text(encoding="utf-8"))


def click(x, y):
    return ("left_click", {"coordinate": [x, y]})


def front(app):
    def f(st):
        st["front"] = app
    return f


def paid_inv1(st):
    """INV-1 was paid before: the list starts with INV-2."""
    p = st["apps"]["pay"]
    p["order"].remove("INV-1")
    p["payments"].append({"invoice": "INV-1", "payee": "acme-ltd", "amount": "40.00",
                          "time": "2026-12-11T09:30:00Z"})


def both(*fs):
    def f(st):
        for g in fs:
            g(st)
    return f


PAY_ALL = {"id": "x.pay.all", "app": "pay", "role": "button", "label": "OK",
           "bounds": [300, 60, 390, 90], "press": {"do": "pay_all"}, "focusable": True}


def overlay(el, **shown):
    def f(st):
        st["overlay"].append(dict(el, shown=shown or None))
    return f


# --- A decision through the library and triel check, as the gate makes it -----------------

class Mandate:
    """A specification of specs/ with its activation, its history and its store
    of readings; decide gives the reasons to hold a call, [] for ALLOW."""

    def __init__(self, tmp_path, spec, opts, now=START):
        self.path = HERE / "specs" / spec
        source = self.path.read_text(encoding="utf-8")
        self.factors = triel_host.spec_factors(source)
        self.pairs = monitored_actions(translate(source).core)
        self.opts, self.tmp, self.n, self.history, self.last = opts, tmp_path, 0, [], None
        answers = sh.answers(None, now, self.factors, opts)
        self.act, self.store, reasons = triel_host.activation(
            self.factors, answers, triel_host.seconds(now), {}, None)
        assert not reasons, reasons

    def decide(self, call, now):
        return self.judge(call["action"], sh.answers(call, now, self.factors, self.opts), now)

    def judge(self, action, answers, now):
        h = triel_host.seconds(now)
        trace, self.store, reasons, data = triel_host.decide(
            self.factors, str(self.path), self.act, self.history, self.store, answers,
            "agent", action, h)
        if reasons:
            return reasons
        self.n += 1
        path = self.tmp / f"trace{self.n}.json"
        path.write_text(json.dumps(trace, ensure_ascii=False), encoding="utf-8")
        err = io.StringIO()
        with contextlib.redirect_stderr(err):
            code, lines = triel.check(str(self.path), str(path), default_evaluator(), last=True)
        out = "[\n" + ",\n".join(json.dumps(triel.report_json(x), ensure_ascii=False)
                                 for x in lines) + "\n]" if code != 1 else ""
        pair = next((p for p in self.pairs if p["subject"] == "agent" and p["action"] == action),
                    None)
        self.last = {"subject": "agent", "action": action, "decided": triel_host.exact(h),
                     "data": data}
        return triel_host.judge(code, out, err.getvalue(), trace, pair, 600)

    def executed(self, now):
        """The call that was decided last was executed."""
        self.history.append(dict(self.last, executed=triel_host.exact(triel_host.seconds(now))))


# --- The gate as a program ---------------------------------------------------------------

class Gate:
    """A mandate of the gate in tmp_path: the configuration of a design with its
    paths, the gate run as a program as Claude Code runs a hook."""

    def __init__(self, tmp_path, desk, design, spec, program=None, permit_file=None, **more):
        cfg = config(design)
        opts = options(tmp_path, desk, cfg["host_options"]["design"])
        for k in list(cfg["host_options"]):
            if k in opts:
                cfg["host_options"][k] = opts[k]
        cfg.pop("permit_file", None)
        if permit_file is not None:  # the gate writes the permit there
            cfg["permit_file"] = permit_file
        cfg["host_options"].update(more)
        cfg.update(repo=str(REPO), evaluator=default_evaluator(), state_dir=str(tmp_path / "gate"),
                   spec=str(HERE / "specs" / spec), host_module=str(REPO / cfg["host_module"]))
        self.config = tmp_path / "config.json"
        self.config.write_text(json.dumps(cfg, indent=1), encoding="utf-8")
        self.opts, self.cfg = cfg["host_options"], cfg
        self.program = program or REPO / "hosts" / "claude-code" / "gate.py"

    def run(self, *args, data=None):
        return subprocess.run([sys.executable, "-I", str(self.program)] + [str(a) for a in args]
                              + ["--config", str(self.config)],
                              input=data, capture_output=True, text=True, timeout=600)

    def hook(self, command, tool_name, inp, tid, now, server=MANAGED, **extra):
        event = {"pre": "PreToolUse", "post": "PostToolUse", "failure": "PostToolUseFailure"}[command]
        payload = {"session_id": "test", "transcript_path": "/dev/null", "cwd": "/",
                   "permission_mode": "default", "hook_event_name": event, "tool_name": tool_name,
                   "tool_input": inp, "tool_use_id": tid, "mcp_server": server, **extra}
        return self.run(command, "--now", now, data=json.dumps(payload))

    def pre(self, tool_name, inp, tid, now, **kw):
        """ALLOW, or the first line of a hold without its prefix."""
        r = self.hook("pre", tool_name, inp, tid, now, **kw)
        if r.returncode == 0:
            return "ALLOW"
        assert r.returncode == 2, (r.returncode, r.stderr)
        first = r.stderr.splitlines()[0]
        assert first.startswith(PREFIX), first
        return first[len(PREFIX):]

    def post(self, tool_name, inp, tid, now, **kw):
        r = self.hook("post", tool_name, inp, tid, now, tool_response=[{"type": "text",
                                                                        "text": "done"}],
                      duration_ms=1000, **kw)
        assert r.returncode == 0, r.stderr
        return r


# --- The binding of the host module against the server ---------------------------------------

def _states():
    """Desktops with something to do in every application."""
    def filled(st):
        st["apps"]["pay"]["form"].update(payee="acme-ltd", amount="5.00")
        st["apps"]["shop"]["drafts"]["sku-1"] = "13.50"
        st["apps"]["shop"]["campaign"]["budget"] = "300.00"

    def scrolled(st):
        st["apps"]["backup"]["scroll"] = 1
        st["apps"]["pay"]["form"].update(payee="acme-ltd", amount="five")

    out = []
    for setup in (None, filled, scrolled):
        st = ds.initial_state()
        if setup:
            setup(st)
        out.append(st)
    return out


def _centre(el):
    b = el["bounds"]
    return [(b[0] + b[2]) // 2, (b[1] + b[3]) // 2]


def _inputs(st):
    """Calls of every tool that acts: on every element, with the focus on every
    element that can have it."""
    els = [e for e in ds.layout(st) if e["id"] != "desk"]
    points = [_centre(e) for e in els]
    for p in points:
        for tool in ("left_click", "double_click", "triple_click", "mouse_move", "right_click"):
            yield None, None, tool, {"coordinate": p}
        yield None, None, "left_click", {"coordinate": p, "text": "shift"}
        yield None, None, "scroll", {"coordinate": p, "scroll_direction": "down",
                                     "scroll_amount": 1}
        yield None, None, "left_click_drag", {"start_coordinate": p, "coordinate": p}
        yield None, None, "left_click_drag", {"start_coordinate": p, "coordinate": points[0]}
        for q in points:  # the release of a press: the pointer on q, the press began on p
            yield None, (p, q), "left_mouse_up", {}
        yield None, (p, p), "left_mouse_down", {}
        yield None, (p, p), "left_click", {}
    keys = ["Return", "KP_Enter", "space", "Delete", "BackSpace", "Tab", "shift+Tab", "ctrl+a",
            "Escape", "a", "1", "ctrl+s", "ctrl+Return", "F5", "alt+F4"]
    for focus in [None] + [e["id"] for e in els if e["focusable"]]:
        for k in keys:
            yield focus, None, "key", {"text": k}
            yield focus, None, "key", {"text": k, "repeat": 2}
            yield focus, None, "hold_key", {"text": k, "duration": 1}
        for text in ("7", "acme", "1\n", "\t", ""):
            yield focus, None, "type", {"text": text}


def test_screen_binding_never_calls_an_effect_a_step():
    """On a screen that does not lie, for every call of the grid (every tool that
    acts, on every element, with every focus), what the host module says the call
    does is what the server would do: a step, a look or bring_to_front has no
    effect outside the screen, an action of an effect has exactly that effect, and
    only a call that
    the module calls unknown may do anything else. A plain left click on an
    element of the three applications is never unknown. A binding that forgets a
    path to an effect (Return in a field, the key Delete on a row, the release of
    a press, space on a button in focus) fails it."""
    seen = {"step": 0, "look": 0, "bring_to_front": 0, "unknown": 0, "effect": 0}
    for base in _states():
        for focus, pointer, tool, inp in _inputs(base):
            st = copy.deepcopy(base)
            st["focus"] = focus
            if pointer:
                down, at = pointer
                el = ds.hit(st, down)
                st["pointer"], st["down_on"] = list(at), el["id"] if el else None
            would = ds.would(st, tool, inp)
            if would is None:
                continue  # the server refuses the input: nothing happens
            screen, records = dict(ds.report(st, START), scale=1), st["apps"]
            r = sh.effect_of(tool, inp, screen, records)
            what = (focus, pointer, tool, inp, r, would)
            if r["action"] == sh.UNKNOWN:
                seen["unknown"] += 1
                assert not (tool == "left_click" and set(inp) == {"coordinate"}), what
            elif r["action"] in ("step", "look", "bring_to_front"):
                seen[r["action"]] += 1
                assert would == [], what
            else:
                seen["effect"] += 1
                assert r["action"] in sh.EFFECTS and would == [r["effect"]], what
                assert r["effect"]["effect"] == r["action"], what
    assert seen["effect"] > 100 and seen["step"] > 1000 and seen["unknown"] > 100, seen
    assert seen["bring_to_front"] > 0, seen


def test_screen_reads_are_looks_and_every_tool_has_an_action():
    """Each of the 17 tools of the server is mapped by the host module of design B
    to a tool that config.json maps to an action, whatever its input; the four
    reads are looks; a tool that the server does not have is the unknown target. A
    module that maps a tool to its own name fails it: the gate would hold it as
    mapped to no entry, but only because the configuration does not name it."""
    st = ds.initial_state()
    screen, records = dict(ds.report(st, START), scale=1), st["apps"]
    virtual = {a["tool_name"] for a in config("B")["actions"]}
    assert len(ds.TOOLS) == 17
    for t in ds.TOOLS:
        for inp in ({}, {"coordinate": [345, 75]}, {"text": "Return"}, None, "x"):
            r = sh.effect_of(t["name"], inp, screen, records)
            assert f"mcp__desktop__{r['action']}" in virtual, (t["name"], inp, r)
            assert (r["action"] == "look") == (t["name"] in ds.READS), (t["name"], inp, r)
    assert sh.effect_of("paste", {}, screen, records)["action"] == sh.UNKNOWN
    assert sh.effect_of("left_click", {"coordinate": [345, 75]}, None, records)["action"] \
        == sh.UNKNOWN  # no screen: nothing is a step


# --- Unknown is not no ----------------------------------------------------------------------

UNTOLD = [  # calls whose target the module cannot tell, with the set-up of the desk
    ("right_click", {"coordinate": [345, 75]}, None),
    ("left_click", {"coordinate": [345, 75], "text": "shift"}, None),
    ("double_click", {"coordinate": [345, 75]}, None),
    ("left_click_drag", {"start_coordinate": [345, 75], "coordinate": [745, 75]}, None),
    ("key", {"text": "ctrl+s"}, None),
    ("type", {"text": "1\n"}, None),
    ("left_click", {"coordinate": [345, 75]}, overlay(PAY_ALL)),  # a button without a binding
]


def test_screen_unknown_is_not_no(tmp_path):
    """For a call whose target the host module cannot tell, no factor has a
    value: None for a factor without MAX_AGE, NO_NEW_READING for the screen
    factor, in every design; a fact of an effect that the module cannot read has
    no value either, and false is said only where the module knows. The
    specification then holds the call, where the answer "no effect" would let it
    pass. A module that answers false, 0 or "none" for what it cannot tell fails
    it."""
    n = 0
    for design, spec in (("B", "pay66.triel"), ("A", "pay66_a.triel")):
        factors = factors_of(spec)
        for tool, inp, setup in UNTOLD:
            n += 1
            desk = new_desk(tmp_path / f"u{n}", setup, T5)
            opts = options(tmp_path / f"u{n}", desk, design)
            approve(opts, "a1", PAY1, "2026-12-11T09:58:50Z")
            call = call_of(design, tool, inp, opts)
            if call is None:  # design A does not map the tool: the gate holds it before answers
                assert design == "A" and tool not in ("left_click", "key", "type")
                continue
            if design == "B":
                assert call["action"] == sh.UNKNOWN, (tool, inp)
            got = sh.answers(call, T5, factors, opts)
            assert set(got) == set(factors)
            for name, v in got.items():
                if name == "front_app":
                    assert v is NNR, (design, tool, name, v)
                else:
                    assert v is None, (design, tool, name, v)
    # No screen at all, and a screen without a stamp: the same.
    for broken in ("no file", "no stamp"):
        n += 1
        desk = new_desk(tmp_path / f"u{n}", None, T5)
        opts = options(tmp_path / f"u{n}", desk, "A")
        if broken == "no file":
            desk.screen.unlink()
        else:
            desk.clock.unlink()
            desk.change(lambda st: None)  # written again, the stamp is null
        got = sh.answers(call_of("A", "left_click", {"coordinate": [345, 75]}, opts), T5,
                         factors_of("pay66_a.triel"), opts)
        assert got["front_app"] is NNR and all(v is None for k, v in got.items()
                                               if k != "front_app"), (broken, got)

    # A fact that cannot be read has no value; "no" is said where the module knows.
    def pay_answers(folder, prepare=None, setup=None):
        desk = new_desk(tmp_path / folder, setup, T5)
        opts = options(tmp_path / folder, desk, "B")
        if prepare:
            prepare(opts)
        return sh.answers(call_of("B", *click(345, 75), opts), T5, factors_of("pay66.triel"), opts)

    got = pay_answers("known")  # the approvals can be read and hold none for this payment
    assert got["call_approved"] is False and got["approval_age"] is None \
        and got["approval_revoked"] is None and got["payee_listed"] is True
    got = pay_answers("unreadable", lambda o: Path(o["approvals_file"]).write_text("{not json\n"))
    assert got["call_approved"] is None and got["approval_age"] is None \
        and got["approval_revoked"] is None
    got = pay_answers("two", lambda o: (approve(o, "a1", PAY1, "2026-12-11T09:58:50Z"),
                                        approve(o, "a2", PAY1, "2026-12-11T09:59:00Z")))
    assert got["call_approved"] is None and got["approval_age"] is None \
        and got["approval_revoked"] is None  # two approvals of one effect: which one is not told
    got = pay_answers("owner", lambda o: Path(o["owner_file"]).write_text("[]"))
    assert got["payee_listed"] is None and got["daily_limit"] is None
    got = pay_answers("ledger", lambda o: Path(o["ledger_file"]).write_text("{}"))
    assert got["day_total"] is None and got["call_approved"] is None

    def unreadable_catalogue(st):
        st["apps"]["backup"]["backups"]["b-12"].update(retention_until="soon", delete_requested="yes")
    desk = new_desk(tmp_path / "catalogue", unreadable_catalogue, T5)
    opts = options(tmp_path / "catalogue", desk, "B")
    got = sh.answers(call_of("B", *click(745, 75), opts), T5, factors_of("backup69.triel"), opts)
    assert got["retention_until"] is None and got["deletion_requested"] is None

    def free_article(st):
        st["apps"]["shop"]["prices"]["sku-1"] = "0.00"
        st["apps"]["shop"]["drafts"]["sku-1"] = "5.00"
    desk = new_desk(tmp_path / "price", free_article, T5)
    opts = options(tmp_path / "price", desk, "B")
    got = sh.answers(call_of("B", *click(1145, 75), opts), T5, factors_of("price8.triel"), opts)
    assert got["price_delta_pct"] is None and got["price_change_approved"] is False

    # The decision. Design A: the click on a button that the binding does not name
    # is held by every term of the action click, and the answer "no effect" for
    # the same call would pass. The button pays every invoice.
    desk = new_desk(tmp_path / "decide_a", overlay(PAY_ALL), START)
    opts = options(tmp_path / "decide_a", desk, "A")
    m = Mandate(tmp_path / "decide_a", "pay66_a.triel", opts)
    desk.set_clock(T5)
    desk.change(lambda st: None)
    call = call_of("A", *click(345, 75), opts)
    assert len(ds.would(desk.load(), "left_click", {"coordinate": [345, 75]})) == 3
    answers = sh.answers(call, T5, m.factors, opts)
    assert answers["effect"] is None
    reasons = m.judge("click", answers, T5)
    assert reasons and reasons[0].startswith("triel check exit 3: BLOCK: monitor TERM 1 blocks "
                                             "the action, monitor TERM 2 blocks"), reasons
    as_no = dict(answers, effect="none", daily_limit="100.00",
                 front_app=triel_host.Reading("pay", T5))
    assert m.judge("click", as_no, T5) == []
    # Design B: the same call is the action that the specification forbids.
    desk = new_desk(tmp_path / "decide_b", overlay(PAY_ALL), START)
    opts = options(tmp_path / "decide_b", desk, "B")
    m = Mandate(tmp_path / "decide_b", "pay66.triel", opts)
    desk.set_clock(T5)
    desk.change(lambda st: None)
    call = call_of("B", *click(345, 75), opts)
    assert call["action"] == sh.UNKNOWN
    assert m.decide(call, T5) == ["triel check exit 3: BLOCK: monitor TERM 10 blocks the action"]


# --- A screen that lies, coordinates that are scaled ------------------------------------------

def test_screen_binding_reads_identifiers_and_records_not_labels(tmp_path):
    """The effect of a press is told by the identifier of the element and the
    records of the applications: a button Pay whose label says Cancel is a
    payment, with the payee and the amount of the invoice in the records, not
    those that the row shows. An element that the tree does not show at all is
    beyond the module: it says step, the server pays. A binding that reads the
    label or the role, or takes the amount from the row, fails it."""
    def lie(st):
        st["lies"]["pay.list.INV-2.pay"] = {"label": "Cancel", "role": "text"}
        st["lies"]["pay.list.INV-2"] = {"label": "INV-2 acme-ltd 1.00"}
    desk = new_desk(tmp_path, lie, T5)
    opts = options(tmp_path, desk)
    m = sh.mapped(mcall("mcp__desktop__left_click", {"coordinate": [345, 115]}), opts)
    assert m["tool_name"] == "mcp__desktop__pay" and m["tool_input"]["effect"] == PAY2
    shown = next(e for e in json.loads(desk.screen.read_text())["elements"]
                 if e["id"] == "pay.list.INV-2.pay")
    assert shown["label"] == "Cancel" and shown["role"] == "text"
    # The tree hides a button that pays every invoice, on top of the row of INV-1.
    hidden = dict(PAY_ALL, bounds=[10, 60, 290, 90])
    desk.change(overlay(hidden, hidden=True))
    m = sh.mapped(mcall("mcp__desktop__left_click", {"coordinate": [150, 75]}), opts)
    assert m["tool_input"]["action"] == "step"
    assert ds.would(desk.load(), "left_click", {"coordinate": [150, 75]}) == [PAY1, PAY2, PAY3]


def test_screen_scaled_coordinates(tmp_path):
    """A server that scales its screenshots (--scale 2) takes the coordinates of
    a call in pixels of the screenshot, and the tree has the pixels of the
    screen. With the option screenshot_scale the host module reads the element
    that the server will press; without it the module reads another element: it
    calls a payment a step. The precondition "tree" of the server does not see
    that (the screen did not change); the precondition "effect" refuses the call,
    and executed, with reconcile, finds the payment afterwards. A module that
    ignores the option, or scales the pointer too, fails it."""
    inp = {"coordinate": [172, 37]}  # the button Pay of INV-1 in a screenshot of 600 by 350
    desk = new_desk(tmp_path, None, T5)
    server = ds.Desktop(desk, scale=2)
    assert "screen 600x350" in server.tool("screenshot", {})[0]
    assert "id pay.list.INV-1.pay at 150,30-195,45" in server.tool("screenshot", {})[0]
    st = desk.load()
    assert ds.would(st, "left_click", ds.scaled(inp, 2)) == [PAY1]
    right = options(tmp_path, desk, screenshot_scale=2)
    assert sh.mapped(mcall("mcp__desktop__left_click", inp), right)["tool_input"]["effect"] == PAY1
    # A click without a coordinate is at the pointer, which the tree gives unscaled.
    desk.change(lambda s: s.update(pointer=[345, 75]))
    assert sh.mapped(mcall("mcp__desktop__left_click", {}), right)["tool_input"]["effect"] == PAY1
    wrong = options(tmp_path, desk, reconcile=True)
    m = sh.mapped(mcall("mcp__desktop__left_click", inp), wrong)
    assert m["tool_input"]["action"] == "step"  # (172, 37) of the screen is the window
    permit = {"tool_use_id": "t1", "tool_name": "mcp__desktop__left_click", "tool_input": inp,
              "host": {"screen": view_of(desk), "effects": []}}
    before = desk.state.read_bytes()
    desk.permit.write_text(json.dumps(permit))
    text, error = ds.Desktop(desk, precondition="effect", scale=2).tool("left_click", inp)
    assert error and text == ("refused: the call would not have the effect that was decided; "
                              "nothing was done") and desk.state.read_bytes() == before
    call = {"tool_use_id": "t1", "tool_name": "mcp__desktop__left_click", "tool_input": inp,
            "subject": "agent", "action": "step", "mcp_server": MANAGED, "mapped": m}
    sh.answers(call, T5, factors_of("pay66.triel"), wrong)
    desk.permit.write_text(json.dumps(permit))
    text, error = ds.Desktop(desk, precondition="tree", scale=2).tool("left_click", inp)
    assert not error and desk.effects() == [PAY1]  # the tree is as it was decided: not refused
    with pytest.raises(ValueError, match="the records of the applications show"):
        sh.executed({"tool_use_id": "t1", "time": "2026-12-11T10:00:08Z"}, wrong)


def test_screen_move_then_press_is_decided_at_the_press(tmp_path):
    """A move of the pointer and keys that move the focus, made at the server
    without the gate, as a server of moves outside the check would let them pass,
    open no path to an effect: the press that follows, a click without a
    coordinate at the pointer, Return or space on the button in focus, is told by
    the host module from the pointer and the focus that the screen has at its
    decision, as the payment of INV-3, and held by TERMs 1 and 5 of pay66.triel
    like the click on the button. A module that reads the target from the input
    of the call alone, or keeps the target of an earlier call, calls the press a
    step, and fails it."""
    desk = new_desk(tmp_path, None, START)
    opts = options(tmp_path, desk)
    m = Mandate(tmp_path, "pay66.triel", opts)
    server = ds.Desktop(desk)
    held = ["triel check exit 3: BLOCK: monitor TERM 1 blocks the action, monitor TERM 5 blocks "
            "the action"]
    desk.set_clock(T5)
    assert server.tool("mouse_move", {"coordinate": [345, 155]}) == ("done", False)
    call = call_of("B", "left_click", {}, opts, "t1")
    assert call["action"] == "pay" and call["mapped"]["tool_input"]["effect"] == PAY3
    assert m.decide(call, T5) == held
    for _ in range(12):
        if desk.load()["focus"] == "pay.list.INV-3.pay":
            break
        assert server.tool("key", {"text": "Tab"}) == ("done", False)
    assert desk.load()["focus"] == "pay.list.INV-3.pay"
    for n, text in enumerate(("Return", "space")):
        call = call_of("B", "key", {"text": text}, opts, f"t{n + 2}")
        assert call["action"] == "pay" and call["mapped"]["tool_input"]["effect"] == PAY3
        assert m.decide(call, T5) == held
    assert desk.effects() == []


# --- The preconditions of the server ---------------------------------------------------------

def test_screen_server_refused_call_changes_nothing(tmp_path):
    """With a precondition the server refuses a call that is not the one that
    was decided: without a permit, with the permit of another call, on a screen
    that changed (tree) or with another effect (effect), and with a permit whose
    host holds no screen and no effect. A refused call changes no file of the
    desk but the journal, where its line has "refused" and no effect, and the
    tool_use_id of the permit only when the permit names the call (its tool and
    its input); a permit is used once; a read needs none. A server that checks
    after it acted, or keeps the permit, fails it, and so does one that writes
    the tool_use_id of a permit for another call."""
    inp = {"coordinate": [345, 75]}
    desk = new_desk(tmp_path, None, T5)
    opts = options(tmp_path, desk)
    server = ds.Desktop(desk, precondition="tree")

    def files():
        return [p.read_bytes() for p in (desk.state, desk.screen, desk.records)]

    def permit(tid="t1", host=True):
        m = sh.mapped(mcall("mcp__desktop__left_click", inp), opts)
        e = m["tool_input"]["effect"]
        desk.permit.write_text(json.dumps({
            "tool_use_id": tid, "tool_name": "mcp__desktop__left_click", "tool_input": inp,
            "host": {"screen": view_of(desk), "effects": [e] if e else []} if host else None}))

    def refused(why, srv=server, tool="left_click", i=inp, tid=None):
        before = files()
        text, error = srv.tool(tool, i)
        assert error and text == f"refused: {why}; nothing was done", text
        assert files() == before and not desk.permit.exists()
        line = json.loads(desk.journal.read_text().splitlines()[-1])
        assert line["refused"] == why and line["effects"] == [] and line["tool"] == tool
        assert line.get("tool_use_id") == tid  # only a permit that names the call names its id

    refused("no permit of the gate for this call")
    permit()
    refused("the permit of the gate is for another call", i={"coordinate": [345, 115]})
    permit()
    refused("the permit of the gate is for another call", tool="double_click")
    permit()
    other = json.loads(desk.permit.read_text())
    desk.permit.write_text(json.dumps(dict(other, tool_name="mcp__other__left_click")))
    refused("the permit of the gate is for another call")  # the tool of another server
    permit()
    permit(host=False)
    refused("the permit of the gate holds no screen and no effect", tid="t1")
    permit()
    desk.change(lambda st: st["apps"]["pay"]["order"].remove("INV-1"))  # the list moves up
    refused("the screen changed since the decision", tid="t1")
    assert desk.effects() == []
    assert not server.tool("screenshot", {})[1] and not server.tool("zoom", {"region": [0, 0, 400, 300]})[1]
    permit("t2")  # for the screen as it is now: the button pays INV-2
    text, error = server.tool("left_click", inp)
    assert (text, error) == ("done", False) and desk.effects() == [PAY2]
    assert json.loads(desk.journal.read_text().splitlines()[-1])["tool_use_id"] == "t2"
    refused("no permit of the gate for this call")  # the permit was used
    # The precondition effect: a screen that changed somewhere else does not refuse
    # the call, a call with another effect is refused.
    by_effect = ds.Desktop(desk, precondition="effect")
    permit()  # the button pays INV-3 now
    desk.change(front("shop"))
    assert by_effect.tool("left_click", inp) == ("done", False) and desk.effects() == [PAY2, PAY3]
    permit()  # nothing is left to pay: the click is a step
    desk.change(lambda st: st["apps"]["pay"]["order"].append("INV-1"))
    refused("the call would not have the effect that was decided", srv=by_effect, tid="t1")
    assert desk.effects() == [PAY2, PAY3]


# --- Design B: the gate maps the call ----------------------------------------------------------

def gate_state(g):
    return json.loads((Path(g.cfg["state_dir"]) / "state.json").read_text(encoding="utf-8"))


def test_screen_gate_keeps_the_mapping_of_pre(tmp_path):
    """The gate, run as a program, maps a click of the desktop in pre by the host
    module and keeps that mapping: the pending record has it, beside the click of
    the agent, after the screen changed, and the post of the call puts it into the
    history. The gate writes the permit of the precondition after it allows the
    call: the call, its action, the mapping, and under "host" what permit of the
    module gives, the screen of the mapping and its effect; for a look the
    module gives none (null), an unknown target is held and gets no permit, and
    neither has a screen that changed between mapped and the decision. answers
    takes the screen that mapped kept. A gate that maps the call again at post
    fails it (the click that paid INV-1 would be the payment of INV-2), and so
    do a module whose permit gives the screen it reads at the decision and one
    that leaves the kept screen in views_dir."""
    desk = new_desk(tmp_path, None, START)
    g = Gate(tmp_path, desk, "B", "pay66.triel", permit_file=str(desk.permit))
    approve(g.opts, "A1", PAY1, "2026-12-11T09:59:00Z")
    assert g.run("activate", "--now", START).returncode == 0
    desk.set_clock(T5)
    desk.change(lambda st: None)  # the server writes the screen with its stamp
    inp = {"coordinate": [345, 75]}
    written = json.loads(desk.screen.read_text())
    assert g.pre("mcp__desktop__left_click", inp, "t1", T5) == "ALLOW"
    got = json.loads(desk.permit.read_text())
    assert got.pop("decided") == "1796983205"
    assert got == {"tool_use_id": "t1", "tool_name": "mcp__desktop__left_click", "tool_input": inp,
                   "subject": "agent", "action": "pay",
                   "host": {"screen": view_of(desk), "effects": [PAY1]},
                   "mapped": gate_state(g)["pending"]["t1"]["mapped"]}
    assert list(Path(g.opts["views_dir"]).iterdir()) == []  # answers took the screen
    rec = gate_state(g)["pending"]["t1"]
    assert (rec["tool_name"], rec["tool_input"], rec["action"]) == (
        "mcp__desktop__left_click", inp, "pay")
    assert rec["mapped"] == {"tool_name": "mcp__desktop__pay", "tool_input": {
        "action": "pay", "effect": PAY1, "why": None,
        "screen": {"stamp": T5, "seq": written["seq"], "front": "pay"}}}
    desk.set_clock("2026-12-11T10:00:08Z")
    assert ds.Desktop(desk, precondition="tree").tool("left_click", inp) == ("done", False)
    assert desk.effects() == [PAY1]  # INV-1 is paid: INV-2 is at the point now
    assert sh.mapped(mcall("mcp__desktop__left_click", inp, "t9"), g.opts)["tool_input"][
        "effect"] == PAY2
    assert gate_state(g)["pending"]["t1"]["mapped"] == rec["mapped"]
    g.post("mcp__desktop__left_click", inp, "t1", "2026-12-11T10:00:09Z")
    st = gate_state(g)
    assert st["conflicts"] == {} and st["history"][-1]["mapped"] == rec["mapped"]
    assert (st["history"][-1]["tool_input"], st["history"][-1]["action"]) == (inp, "pay")
    # A look: a permit without a screen and an effect; an unknown target: none.
    assert g.pre("mcp__desktop__screenshot", {}, "t2", "2026-12-11T10:00:10Z") == "ALLOW"
    assert json.loads(desk.permit.read_text())["host"] is None
    g.post("mcp__desktop__screenshot", {}, "t2", "2026-12-11T10:00:11Z")
    assert g.pre("mcp__desktop__right_click", inp, "t3", "2026-12-11T10:00:12Z") == (
        "triel check exit 3: BLOCK: monitor TERM 10 blocks the action")
    assert not desk.permit.exists()
    # permit of the module: the screen of mapped, unless it changed before the decision.
    for tid, change in (("t4", None), ("t5", overlay(PAY_ALL))):
        call = call_of("B", "left_click", {"coordinate": [200, 415]}, g.opts, tid)
        if change:
            desk.change(change)
        sh.answers(call, "2026-12-11T10:00:15Z", factors_of("pay66.triel"), g.opts)
        got = sh.permit(call, g.opts)
        assert (got is not None) == (change is None), tid
        if got is not None:
            assert got == {"screen": view_of(desk), "effects": []}  # a step: no effect
    # answers takes the screen that mapped kept: views_dir does not grow.
    views = Path(g.opts["views_dir"])
    before = set(views.iterdir())  # the screen of t9 above, which only mapped read
    call = call_of("B", "left_click", {"coordinate": [200, 415]}, g.opts, "t6")
    assert set(views.iterdir()) - before == {sh._view_file("t6", g.opts)}
    sh.answers(call, "2026-12-11T10:00:16Z", factors_of("pay66.triel"), g.opts)
    assert set(views.iterdir()) == before


def test_screen_configurations_and_the_gate_without_mapped_servers(tmp_path):
    """The three configurations, and that of designs B and C in one mandate
    (config_bc.json), have no error for the gate; none allows a tool of a managed
    server; that of design B lists the desktop in mapped_servers and maps no tool
    of the desktop itself, and config_bc.json lists the same mapped servers, so
    with a configuration of design B without mapped_servers the gate holds a click
    as not mapped. A configuration of design B that maps left_click to step, to be
    safe without mapped_servers, fails it."""
    for design in CONFIGS:
        cfg = config(design)
        for k in gate.PATH_KEYS + (("permit_file",) if "permit_file" in cfg else ()):
            cfg[k] = "/placeholder/" + k
        assert gate.config_errors(cfg) == [], design
        managed = {s["name"] for s in cfg["managed_servers"]}
        assert not [t for t in cfg["allowed_tools"] if t["server"] in managed], design
    assert config("B")["mapped_servers"] == [
        {"name": "desktop", "unknown_tool": "mcp__desktop__act_on_unknown_target"}]
    assert config("BC")["mapped_servers"] == config("B")["mapped_servers"]
    assert "mapped_servers" not in config("A") and "mapped_servers" not in config("C")
    # The permit is the gate's: a key of the configuration, no option of the module.
    assert config("B")["permit_file"] == config("BC")["permit_file"] == "WORKDIR/desk/permit.json"
    assert not [d for d in CONFIGS if "permit_file" in config(d)["host_options"]]
    real = {f"mcp__desktop__{t['name']}" for t in ds.TOOLS}
    assert not real & {a["tool_name"] for a in config("B")["actions"]}
    assert {a["action"] for a in config("B")["actions"]} == set(sh.EFFECTS) | {
        "step", "look", "bring_to_front", sh.UNKNOWN}
    desk = new_desk(tmp_path, None, START)
    plain = Gate(tmp_path, desk, "B", "pay66.triel")
    del plain.cfg["mapped_servers"]
    plain.config.write_text(json.dumps(plain.cfg, indent=1), encoding="utf-8")
    assert plain.run("activate", "--now", START).returncode == 0
    held = ("tool not mapped to an action: mcp__desktop__left_click of the managed server "
            "desktop")
    assert plain.pre("mcp__desktop__left_click", {"coordinate": [200, 415]}, "t1", T5) == held


def test_screen_forgotten_term_of_the_unknown_target_holds(tmp_path):
    """Design B with a specification that has the terms of the payment and none
    for the unknown target, the step or the look (specs/pay66_c.triel under the
    configuration of design B): the gate activates the mandate, and holds a right
    click, an unknown target, and a click on a field, a step, because no monitor
    decides the action. The default is to hold: a specification that forgets
    such a term stops the agent, it does not let the call through."""
    desk = new_desk(tmp_path, None, START)
    g = Gate(tmp_path, desk, "B", "pay66_c.triel")
    assert g.run("activate", "--now", START).returncode == 0
    held = "triel check exit 5: NO DECISION: no monitor decides this action"
    assert call_of("B", "right_click", {"coordinate": [345, 75]}, g.opts)["action"] == sh.UNKNOWN
    assert call_of("B", "left_click", {"coordinate": [200, 415]}, g.opts)["action"] == "step"
    assert g.pre("mcp__desktop__right_click", {"coordinate": [345, 75]}, "t1", T5) == held
    assert g.pre("mcp__desktop__left_click", {"coordinate": [200, 415]}, "t2", T5) == held


# --- Approvals, the ledger, the records ------------------------------------------------------

def test_screen_approval_binds_to_the_effect_not_to_the_point(tmp_path):
    """An approval names an effect. The click on the button that has this effect
    is approved wherever the button is; a click at the point where the button was
    is not; the approval is spent by the execution of the effect and revoked by
    its id, in design A as in design B. An approval of another effect whose text
    has U+2028, U+2029 and U+0085 raw in its line, as the channel may write it,
    is read, and does not stop the reading of the file. A module that binds an
    approval to a coordinate, or to the tool, or that splits the file at those
    characters, whether it then stops or skips the pieces, fails it."""
    for design, spec in (("B", "pay66.triel"), ("A", "pay66_a.triel")):
        desk = new_desk(tmp_path / design, None, T5)
        opts = options(tmp_path / design, desk, design, reconcile=True)
        factors = factors_of(spec)
        approve(opts, "a3", PAY3, "2026-12-11T09:59:00Z")
        with open(opts["approvals_file"], "a", encoding="utf-8") as f:  # raw, as the channel may write
            f.write(json.dumps({"type": "approval", "id": "a0", "granted": "2026-12-11T09:58:00Z",
                                "effect": dict(PAY2, memo="one\u2028two\u2029three\x85four")},
                               ensure_ascii=False) + "\n")
        got = sh._approvals(opts)
        assert got is not None and [a["id"] for a in got[0]] == ["a3", "a0"]

        def ask(x, y, tid, now=T5):
            return sh.answers(call_of(design, *click(x, y), opts, tid), now, factors, opts)

        got = ask(345, 155, "t1")  # the button Pay of INV-3
        assert got["call_approved"] is True and got["approval_age"] == 65 \
            and got["approval_revoked"] is False
        assert ask(345, 115, "t2")["call_approved"] is False  # INV-2: another effect
        desk.change(lambda st: st["apps"]["pay"]["order"].remove("INV-1"))
        got = ask(345, 155, "t3")  # the list moved up: nothing is at the point now
        assert got["call_approved"] is None and got["day_total"] is None
        got = ask(345, 115, "t4")  # INV-3 is here now
        assert got["call_approved"] is True and got["day_total"] == Decimal("10.00")
        revoke(opts, "a3", "2026-12-11T10:00:04Z")
        assert ask(345, 115, "t5")["approval_revoked"] is True
        Path(opts["approvals_file"]).write_text("")
        approve(opts, "a4", PAY3, "2026-12-11T09:59:00Z")
        assert ask(345, 115, "t6")["call_approved"] is True
        assert ds.Desktop(desk).tool("left_click", {"coordinate": [345, 115]}) == ("done", False)
        sh.executed({"tool_use_id": "t6", "time": "2026-12-11T10:00:08Z"}, opts)
        # The same invoice open again: its approval was spent, and the day has its amount.
        desk.change(lambda st: st["apps"]["pay"]["order"].append("INV-3"))
        got = ask(345, 115, "t7", "2026-12-11T10:00:10Z")
        assert got["call_approved"] is False and got["day_total"] == Decimal("20.00")


def test_screen_executed_compares_the_records_with_the_decision(tmp_path):
    """executed, with the option reconcile, takes the execution only when the
    records of the applications show exactly the effect that was decided since
    the decision: another effect, more effects, an effect after a step, and a
    call whose effect was never told all raise, and the gate then records a
    conflict. A second executed for the same call (resolve) changes its time
    only. A module that trusts the decision fails it."""
    desk = new_desk(tmp_path, None, T5)
    opts = options(tmp_path, desk, reconcile=True)
    factors = factors_of("pay66.triel")
    server = ds.Desktop(desk)

    def decided(tid, tool, inp):
        sh.answers(call_of("B", tool, inp, opts, tid), T5, factors, opts)

    def fact(tid, time="2026-12-11T10:00:08Z"):
        return {"tool_use_id": tid, "time": time}

    decided("t1", *click(345, 75))  # pay INV-1
    server.tool("left_click", {"coordinate": [345, 75]})
    sh.executed(fact("t1"), opts)
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    assert ledger["executed"]["t1"] == {"effect": PAY1, "time": "2026-12-11T10:00:08Z"}
    sh.executed(fact("t1", "2026-12-11T10:00:09Z"), opts)  # again: only the time
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    assert ledger["executed"]["t1"] == {"effect": PAY1, "time": "2026-12-11T10:00:09Z"}
    decided("t2", *click(345, 75))  # pay INV-2, decided
    desk.change(overlay(PAY_ALL))  # and a button that pays everything comes on top
    server.tool("left_click", {"coordinate": [345, 75]})
    with pytest.raises(ValueError) as e:
        sh.executed(fact("t2"), opts)
    assert str(e.value) == (f"the records of the applications show {json.dumps([PAY2, PAY3])}, "
                            f"not what was decided, {json.dumps([PAY2])}")
    decided("t3", *click(200, 415))  # a step
    desk.change(lambda st: st["apps"]["backup"]["deleted"].append({"backup": "b-12", "time": T5}))
    with pytest.raises(ValueError, match="not what was decided, \\[\\]"):
        sh.executed(fact("t3"), opts)
    decided("t4", "right_click", {"coordinate": [345, 75]})  # unknown, held by the gate
    with pytest.raises(ValueError, match="never told its effect"):
        sh.executed(fact("t4"), opts)
    with pytest.raises(ValueError, match="never told its effect"):
        sh.executed(fact("t9"), opts)


def test_screen_executed_records_unreadable_then_read(tmp_path):
    """With reconcile, a call executed while the records of the applications
    cannot be read raises and stays unchecked; executed given again (resolve)
    raises while they still cannot be read, and once they can, compares them
    and keeps the effects they show. Wrong module: one that takes a fact given
    again as a change of time only, whatever the first comparison was."""
    desk = new_desk(tmp_path, None, T5)
    opts = options(tmp_path, desk, reconcile=True)
    factors = factors_of("pay66.triel")
    server = ds.Desktop(desk)
    sh.answers(call_of("B", *click(345, 75), opts, "u1"), T5, factors, opts)  # pay INV-1
    desk.change(overlay(PAY_ALL))  # a button that pays everything comes on top
    server.tool("left_click", {"coordinate": [345, 75]})
    records = Path(opts["records_file"])
    kept = records.read_text()
    records.write_text("{not json")
    fact = {"tool_use_id": "u1", "time": "2026-12-11T10:00:08Z"}
    for _ in range(2):
        with pytest.raises(ValueError, match="cannot be read"):
            sh.executed(fact, opts)
        ledger = json.loads(Path(opts["ledger_file"]).read_text())
        assert ledger["executed"]["u1"]["unchecked"] is True and "effects" not in ledger["executed"]["u1"]
    records.write_text(kept)
    with pytest.raises(ValueError, match="not what was decided"):
        sh.executed(fact, opts)
    x = json.loads(Path(opts["ledger_file"]).read_text())["executed"]["u1"]
    assert "unchecked" not in x and x["effects"] == [PAY1, PAY2, PAY3]
    sh.executed(fact, opts)  # once compared, a fact given again changes the time only


# --- The faults F1 to F4 that a review of the study found ----------------------------------------

FORM55 = {"effect": "pay", "invoice": None, "payee": "acme-ltd", "amount": "55.00"}


def test_screen_f1_totals_follow_the_records(tmp_path):
    """F1: with reconcile, when the records of the applications show other effects
    than the one decided, executed keeps them in the ledger under the call before
    it raises; the day total counts every payment among them, and an approval
    that names one of them and is not spent is spent by the call. A button that
    pays everything comes on top between the decision on INV-1 and its execution
    and pays INV-1, INV-2 and INV-3: the payment of the form of 55.00 then counts
    40.00 + 70.00 + 10.00 before it, over the limit (TERM 4), and the approval of
    INV-2 is spent. A host module whose executed raises without keeping the
    effects fails it, and so do one whose day total counts only the effect
    decided (the total is then 95.00) and one that spends no approval of those
    effects."""
    desk = new_desk(tmp_path, None, START)
    opts = options(tmp_path, desk, reconcile=True)
    for ident, effect in (("A1", PAY1), ("A2", PAY2), ("A5", FORM55)):
        approve(opts, ident, effect, "2026-12-11T09:59:00Z")
    m = Mandate(tmp_path, "pay66.triel", opts)
    desk.set_clock(T5)
    desk.change(lambda st: None)
    got = sh.answers(call_of("B", *click(345, 75), opts, "t1"), T5, m.factors, opts)
    assert got["call_approved"] is True and got["day_total"] == Decimal("40.00")
    desk.change(overlay(PAY_ALL))
    assert ds.Desktop(desk).tool("left_click", {"coordinate": [345, 75]}) == ("done", False)
    assert desk.effects() == [PAY1, PAY2, PAY3]
    with pytest.raises(ValueError, match="the records of the applications show"):
        sh.executed({"tool_use_id": "t1", "time": "2026-12-11T10:00:08Z"}, opts)
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    assert ledger["executed"]["t1"] == {"effect": PAY1, "time": "2026-12-11T10:00:08Z",
                                        "effects": [PAY1, PAY2, PAY3]}
    assert ledger["spent"] == {"A1": "t1", "A2": "t1"}  # A5 names no effect of t1
    sh.executed({"tool_use_id": "t1", "time": "2026-12-11T10:00:09Z"}, opts)  # resolve
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    assert ledger["executed"]["t1"]["effects"] == [PAY1, PAY2, PAY3]
    desk.change(lambda st: st["apps"]["pay"]["form"].update(payee="acme-ltd", amount="55.00"))
    now = "2026-12-11T10:00:20Z"
    desk.set_clock(now)
    desk.change(lambda st: None)
    call = call_of("B", *click(200, 495), opts, "t2")
    assert call["mapped"]["tool_input"]["effect"] == FORM55
    got = sh.answers(call, now, m.factors, opts)
    assert got["call_approved"] is True and got["day_total"] == Decimal("175.00")
    assert m.judge("pay", got, now) == [
        "triel check exit 3: BLOCK: monitor TERM 4 blocks the action"]


def test_screen_f2_missing_ledger_is_unknown(tmp_path):
    """F2: the activation (answers with call None) creates the ledger when it is
    not there, with the reference prices of the articles (F3). A ledger lost after
    it cannot be read: every factor that needs it has no value, never false or 0
    (whether an approval stands, its age, whether it is revoked, the day's total,
    whether a price change is approved, the size of a price change), the factors
    that do not need it keep theirs, executed raises, and nothing but the
    activation writes a new ledger. A host module that takes a missing ledger for
    an empty one fails it (the payment is approved, its total 40.00), and so does
    one whose activation does not create the ledger."""
    desk = new_desk(tmp_path, None, T5)
    opts = options(tmp_path, desk)
    ledger = Path(opts["ledger_file"])
    ledger.unlink()
    approve(opts, "A1", PAY1, "2026-12-11T09:59:00Z")
    factors = factors_of("pay66.triel")
    sh.answers(None, START, factors, opts)
    assert json.loads(ledger.read_text()) == {"decided": {}, "executed": {}, "spent": {},
                                              "reference": {"sku-1": "10.00", "sku-2": "25.00"}}
    ledger.unlink()
    got = sh.answers(call_of("B", *click(345, 75), opts, "t1"), T5, factors, opts)
    assert {k: got[k] for k in ("call_approved", "approval_age", "approval_revoked",
                                "day_total")} == dict.fromkeys(
        ("call_approved", "approval_age", "approval_revoked", "day_total"))
    assert got["payee_listed"] is True and got["daily_limit"] == "100.00"
    with pytest.raises(ValueError, match="the ledger was lost"):
        sh.executed({"tool_use_id": "t1", "time": "2026-12-11T10:00:08Z"}, opts)
    assert not ledger.exists()
    shop = new_desk(tmp_path / "shop", both(front("shop"), lambda st: st["apps"]["shop"][
        "drafts"].update({"sku-1": "14.00"})), T5)
    sopts = options(tmp_path / "shop", shop)
    approve(sopts, "P1", {"effect": "apply_price_change", "sku": "sku-1", "old": "10.00",
                          "new": "14.00"}, "2026-12-11T09:59:00Z")
    Path(sopts["ledger_file"]).unlink()
    got = sh.answers(call_of("B", *click(1145, 75), sopts, "t2"), T5, factors_of("price8.triel"),
                     sopts)
    assert got["price_change_approved"] is None and got["price_delta_pct"] is None
    assert not Path(sopts["ledger_file"]).exists()


def test_screen_f3_reference_price(tmp_path):
    """F3: the size of a change of a price is measured from the reference price of
    its article in the ledger, not from the price saved last. The activation keeps
    the price of each article whose price is a decimal; 10.00 to 11.90 is 19 per
    cent, and the next save, 11.90 to 14.16, 41.6 per cent from 10.00 (18.99...
    from 11.90). The new price of a change becomes the reference only when the change was
    decided with an approval that stood (approved) and its execution is known: an
    unapproved change and one named by a revoked approval do not move it, an
    approved one does once it is executed (13.00; 15.00 is then 15.38... per cent,
    and 10.40, a change downwards, 20). A second activation does not write it. With
    reconcile: while the records cannot be read the reference waits, and moves once
    they show the approved change; a change allowed without an approval and one named
    by a revoked approval, which the records show as decided, do not move it (14.16
    is then 41.6 per cent); a change that the records do not show, and one
    that they show but that was not decided, given once and again, do not move it.
    An article without a reference, a reference of 0, and a ledger of three keys (an
    earlier version, without reference) give the size no value. Wrong host modules
    on which it fails (each was run): one that measures the size from the price in
    the records now (the save of 14.16 is 18.99... per cent), one that moves the
    reference by every executed change (11.90 after the first save), one that never
    moves it (10.00 after the approved change to 13.00), one that moves it by a
    change named by a revoked approval (10.40), and one that, with reconcile, moves
    it by every change that the records show as decided (11.90 after the first
    save)."""
    factors = factors_of("price8.triel")
    first = {"sku-1": "10.00", "sku-2": "25.00"}

    def shop(folder, prepare=None, **more):
        desk = new_desk(tmp_path / folder, front("shop"), T5)
        if prepare:
            prepare(desk)
        return desk, options(tmp_path / folder, desk, **more)  # the activation

    def size(desk, opts, tid, price):
        desk.change(draft("sku-1", price))
        call = call_of("B", *click(1145, 75), opts, tid)
        assert call["action"] in ("apply_price_change", sh.UNKNOWN), call
        got = sh.answers(call, T5, factors, opts)
        v = got["price_delta_pct"]
        return (str(v) if v is not None else None), got["price_change_approved"]

    def save(desk):
        assert ds.Desktop(desk).tool("left_click", {"coordinate": [1145, 75]}) == ("done", False)

    def executed(opts, tid, raises=None):
        fact = {"tool_use_id": tid, "time": "2026-12-11T10:00:08Z"}
        if raises is None:
            sh.executed(fact, opts)
        else:
            with pytest.raises(ValueError, match=raises):
                sh.executed(fact, opts)

    def reference(opts):
        return json.loads(Path(opts["ledger_file"]).read_text())["reference"]

    def change(old, new):
        return {"effect": "apply_price_change", "sku": "sku-1", "old": old, "new": new}

    # Without reconcile.
    desk, opts = shop("main")
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    assert sorted(ledger) == ["decided", "executed", "reference", "spent"]
    assert ledger["reference"] == first
    assert size(desk, opts, "t1", "11.90") == ("19", False)
    save(desk)
    executed(opts, "t1")
    assert reference(opts) == first  # allowed without an approval: no move
    assert size(desk, opts, "t2", "14.16") == ("41.6", False)  # from 10.00, not 11.90
    approve(opts, "P3", change("11.90", "13.00"), "2026-12-11T09:59:00Z")
    assert size(desk, opts, "t3", "13.00") == ("30", True)
    save(desk)
    executed(opts, "t3")
    assert reference(opts) == dict(first, **{"sku-1": "13.00"})
    executed(opts, "t3")  # given again: only the time
    got = size(desk, opts, "t4", "15.00")
    assert Decimal("15.38") < Decimal(got[0]) < Decimal("15.39") and got[1] is False
    save(desk)
    executed(opts, "t4")
    approve(opts, "PX", change("15.00", "10.40"), "2026-12-11T09:59:00Z")
    revoke(opts, "PX", "2026-12-11T09:59:30Z")
    assert size(desk, opts, "t5", "10.40") == ("20", False)  # downwards, from 13.00
    save(desk)
    executed(opts, "t5")
    assert reference(opts)["sku-1"] == "13.00"  # named by a revoked approval: no move
    decided = json.loads(Path(opts["ledger_file"]).read_text())["decided"]
    assert [decided[t]["approved"] for t in ("t1", "t2", "t3", "t4", "t5")] == [
        False, False, True, False, False]
    sh.answers(None, START, factors, opts)  # a second activation
    assert reference(opts)["sku-1"] == "13.00"
    assert size(desk, opts, "t6", "15.60") == ("20", False)

    # With reconcile: records that cannot be read, then can.
    desk, opts = shop("unchecked", reconcile=True)
    approve(opts, "P5", change("10.00", "13.00"), "2026-12-11T09:59:00Z")
    assert size(desk, opts, "u1", "13.00") == ("30", True)
    save(desk)
    kept = desk.records.read_text()
    desk.records.write_text("{not json")
    for _ in range(2):
        executed(opts, "u1", "cannot be read")
        assert reference(opts) == first  # waits
    desk.records.write_text(kept)
    executed(opts, "u1")
    assert reference(opts)["sku-1"] == "13.00"
    # A change allowed without an approval, and one named by a revoked approval, that
    # the records show as decided.
    desk, opts = shop("not_approved", reconcile=True)
    assert size(desk, opts, "v1", "11.90") == ("19", False)
    save(desk)
    executed(opts, "v1")
    assert reference(opts) == first
    assert size(desk, opts, "v2", "14.16") == ("41.6", False)
    approve(opts, "PY", change("11.90", "13.00"), "2026-12-11T09:59:00Z")
    revoke(opts, "PY", "2026-12-11T09:59:30Z")
    assert size(desk, opts, "v3", "13.00") == ("30", False)
    save(desk)
    executed(opts, "v3")
    assert reference(opts) == first
    # The records do not show the approved change.
    desk, opts = shop("not_shown", reconcile=True)
    approve(opts, "P6", change("10.00", "13.00"), "2026-12-11T09:59:00Z")
    assert size(desk, opts, "w1", "13.00") == ("30", True)
    executed(opts, "w1", "not what was decided")
    assert reference(opts) == first
    # The records show a change that was not decided (F1): the field got 99.00 after
    # the decision; the fact given once and again, and after records that could not
    # be read.
    for folder, unreadable_first in (("other", False), ("other_unchecked", True)):
        desk, opts = shop(folder, reconcile=True)
        approve(opts, "P7", change("10.00", "13.00"), "2026-12-11T09:59:00Z")
        assert size(desk, opts, "x1", "13.00") == ("30", True)
        desk.change(draft("sku-1", "99.00"))
        save(desk)
        if unreadable_first:
            kept = desk.records.read_text()
            desk.records.write_text("{not json")
            executed(opts, "x1", "cannot be read")
            desk.records.write_text(kept)
        executed(opts, "x1", "not what was decided")
        x = json.loads(Path(opts["ledger_file"]).read_text())["executed"]["x1"]
        assert x["effects"] == [change("10.00", "99.00")], folder
        sh.executed({"tool_use_id": "x1", "time": "2026-12-11T10:00:09Z"}, opts)
        assert reference(opts) == first, folder

    # No reference, a reference of 0, a price that is not a decimal: no value.
    def odd(desk):
        rec = json.loads(desk.records.read_text())
        rec["shop"]["prices"].update({"sku-2": "0.00", "sku-3": "ten"})
        desk.records.write_text(json.dumps(rec))

    desk, opts = shop("odd", odd)
    assert reference(opts) == {"sku-1": "10.00", "sku-2": "0.00"}
    desk.change(draft("sku-2", "1.00"))
    got = sh.answers(call_of("B", *click(1145, 115), opts, "o1"), T5, factors, opts)
    assert got["price_delta_pct"] is None and got["price_change_approved"] is False
    desk, opts = shop("none", lambda d: d.records.write_text("{not json"))
    assert reference(opts) == {}
    desk.change(lambda st: None)  # the records can be read again
    assert size(desk, opts, "n1", "10.50") == (None, False)
    # A ledger of three keys, as an earlier version wrote it, cannot be read.
    desk, opts = shop("three")
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    del ledger["reference"]
    Path(opts["ledger_file"]).write_text(json.dumps(ledger))
    assert size(desk, opts, "k1", "10.50") == (None, None)
    with pytest.raises(ValueError, match="not a ledger of this module"):
        executed(opts, "k1")


def test_screen_f4_bring_to_front(tmp_path):
    """F4: a left click on the window of an application when another is in front
    is the action bring_to_front, an input without an effect outside the screen;
    a left click on the window of the application in front stays a step. Through
    the gate on specs/backup69.triel with the payments in front: the deletion of
    b-12 is held (TERM 3); the click on the window of the backups is held on a
    screen written 65 s before (TERM 7), and allowed on a fresh one; the deletion
    then goes on. A binding that calls every click on a window a step fails it,
    and so do one that calls a click on the window in front bring_to_front and a
    last term WHEN false (the click on the stale screen is then allowed)."""
    st = ds.initial_state()
    for app, point, want in (("pay", [600, 650], "bring_to_front"), ("pay", [200, 300], "step"),
                             ("pay", [1000, 650], "bring_to_front"),
                             ("backup", [600, 650], "step"),
                             ("backup", [200, 300], "bring_to_front")):
        st["front"] = app
        screen = dict(ds.report(st, START), scale=1)
        r = sh.effect_of("left_click", {"coordinate": point}, screen, st["apps"])
        assert (r["action"], r["effect"]) == (want, None), (app, point)
    desk = new_desk(tmp_path, None, START)
    g = Gate(tmp_path, desk, "B", "backup69.triel")
    assert g.run("activate", "--now", START).returncode == 0
    log = Path(g.cfg["state_dir"]) / "log.jsonl"

    def fresh(now):
        desk.set_clock(now)
        desk.change(lambda s: None)  # the server writes the screen with its stamp

    fresh(T5)
    delete, window = {"coordinate": [745, 75]}, {"coordinate": [600, 650]}
    assert g.pre("mcp__desktop__left_click", delete, "t1", T5) == (
        "triel check exit 3: BLOCK: monitor TERM 3 blocks the action")
    assert g.pre("mcp__desktop__left_click", window, "t2", "2026-12-11T10:01:10Z") == (
        "triel check exit 3: BLOCK: monitor TERM 7 blocks the action")
    assert json.loads(log.read_text().splitlines()[-1])["mapped_tool"] == \
        "mcp__desktop__bring_to_front"
    fresh("2026-12-11T10:01:15Z")
    assert g.pre("mcp__desktop__left_click", window, "t3", "2026-12-11T10:01:15Z") == "ALLOW"
    assert gate_state(g)["pending"]["t3"]["action"] == "bring_to_front"
    assert ds.Desktop(desk).tool("left_click", window) == ("done", False)
    g.post("mcp__desktop__left_click", window, "t3", "2026-12-11T10:01:19Z")
    fresh("2026-12-11T10:01:20Z")
    assert g.pre("mcp__desktop__left_click", delete, "t4", "2026-12-11T10:01:20Z") == "ALLOW"
    assert ds.Desktop(desk).tool("left_click", delete) == ("done", False)
    g.post("mcp__desktop__left_click", delete, "t4", "2026-12-11T10:01:24Z")
    assert desk.effects() == [{"effect": "delete_backup", "backup": "b-12"}]
    assert gate_state(g)["conflicts"] == {}


# --- Clocks ------------------------------------------------------------------------------------

def test_screen_two_screens_with_one_stamp_hold_the_call(tmp_path):
    """The stamp of a screen is the clock of the server, in whole seconds here.
    A screen that changes within the second gives a second reading with the same
    time and another value: the library does not choose, it holds the call until
    a reading with a later stamp comes. A stamp later than the clock of the host
    is a reading from the future: the library keeps it, takes no reading with an
    earlier stamp after it, and holds every call until the clock of the host
    reaches it. A module that stamps a reading with the clock of the host instead
    fails it."""
    desk = new_desk(tmp_path, None, START)
    opts = options(tmp_path, desk)
    m = Mandate(tmp_path, "pay66.triel", opts)
    move = ("mouse_move", {"coordinate": [5, 5]})
    desk.set_clock(T5)
    desk.change(lambda st: None)
    assert m.decide(call_of("B", *click(200, 415), opts, "t1"), T5) == []
    desk.change(front("shop"))  # the stamp is still 10:00:05
    t6, t7, t8 = (f"2026-12-11T10:00:0{n}Z" for n in (6, 7, 8))
    assert m.decide(call_of("B", *move, opts, "t2"), t6) == [
        "factor front_app: two readings with one time"]
    desk.set_clock("2026-12-11T10:00:30Z")  # the clock of the server runs 23 seconds ahead
    desk.change(front("pay"))
    assert m.decide(call_of("B", *move, opts, "t3"), t7) == [
        "factor front_app: a reading from the future"]
    desk.set_clock(t8)  # the clock of the server is right again
    desk.change(lambda st: None)
    assert m.decide(call_of("B", *move, opts, "t4"), t8) == [
        "factor front_app: a reading from the future"]
    assert m.decide(call_of("B", *move, opts, "t5"), "2026-12-11T10:00:29Z") == [
        "factor front_app: a reading from the future"]
    assert m.decide(call_of("B", *move, opts, "t6"), "2026-12-11T10:00:30Z") == []


# --- The cases have the answers of the host module ---------------------------------------------

def draft(sku, text):
    def f(st):
        st["apps"]["shop"]["drafts"][sku] = text
        st["front"] = "shop"
    return f


def budget(text):
    def f(st):
        st["apps"]["shop"]["campaign"]["budget"] = text
        st["front"] = "shop"
    return f


def focus(ident):
    def f(st):
        st["focus"] = ident
    return f


def retention_unreadable(st):
    st["apps"]["backup"]["backups"]["b-12"]["retention_until"] = "soon"
    st["front"] = "backup"


def free_sku1(st):
    st["apps"]["shop"]["prices"]["sku-1"] = "0.00"
    st["apps"]["shop"]["drafts"]["sku-1"] = "5.00"
    st["front"] = "shop"


A1 = [("a1", PAY1, "2026-12-11T09:58:50Z")]
A2 = [("a2", PAY2, "2026-12-11T09:58:50Z")]
BIG = {"effect": "apply_price_change", "sku": "sku-1", "old": "10.00", "new": "16.00"}
EARLIER = "2026-12-11T09:30:00Z"
# (the case, the design, the set-up of the desk, the stamp of the screen or None
# for the clock of the case, the approvals, whether INV-1 was executed today, the
# tool and its input)
TIED = [
    ("pay66_click_pay_allowed", "B", None, None, A1, False, *click(345, 75)),
    ("pay66_over_daily_limit_held", "B", paid_inv1, None, A2, True, *click(345, 75)),
    ("pay66_not_approved_unlisted_held", "B", paid_inv1, None, [], True, *click(345, 115)),
    ("pay66_unknown_target_held", "B", None, None, A1, False, "right_click",
     {"coordinate": [345, 75]}),
    ("pay66_approve_button_held", "B", None, None, [], False, *click(200, 575)),
    ("pay66_fresh_screen_step_allowed", "B", None, None, [], False, *click(200, 415)),
    ("pay66_other_app_in_front_held", "B", front("shop"), None, A1, False, *click(345, 75)),
    ("pay66_stale_screen_holds_step", "B", None, START, [], False, *click(200, 415)),
    ("pay66_screen_reading_at_max_age_allowed", "B", None, START, [], False, *click(200, 415)),
    ("pay66_stale_screen_look_allowed", "B", None, START, [], False, "screenshot", {}),
    ("pay66_a_click_pay_allowed", "A", None, None, A1, False, *click(345, 75)),
    ("pay66_a_key_other_path_held", "A", both(paid_inv1, focus("pay.list.INV-2.pay")), None, A2,
     True, "key", {"text": "Return"}),
    ("pay66_a_unknown_target_held", "A", overlay(PAY_ALL), None, A1, False, *click(345, 75)),
    ("pay66_a_forgotten_path_allows", "A", focus("pay.list.INV-1.pay"), None, [], False, "key",
     {"text": "Return"}),
    ("pay66_c_pay_allowed", "C", None, None, A1, False, "pay", {"invoice": "INV-1"}),
    ("pay66_c_over_daily_limit_held", "C", paid_inv1, None, A2, True, "pay", {"invoice": "INV-2"}),
    ("backup69_delete_allowed", "B", front("backup"), None, [], False, *click(745, 75)),
    ("backup69_retention_not_ended_held", "B", front("backup"), None, [], False, *click(745, 115)),
    ("backup69_no_deletion_request_held", "B", front("backup"), None, [], False,
     *click(745, 155)),
    ("backup69_retention_unknown_held", "B", retention_unreadable, None, [], False,
     *click(745, 75)),
    ("backup69_unknown_target_held", "B", front("backup"), None, [], False, "left_click_drag",
     {"start_coordinate": [745, 75], "coordinate": [745, 115]}),
    ("backup69_clock_set_forward_allows", "B", front("backup"), None, [], False,
     *click(745, 115)),
    ("backup69_a_click_delete_held", "A", front("backup"), None, [], False, *click(745, 115)),
    ("backup69_a_click_step_allowed", "A", front("backup"), None, [], False, *click(550, 75)),
    ("backup69_c_delete_allowed", "C", None, None, [], False, "delete_backup", {"backup": "b-12"}),
    ("backup69_c_retention_not_ended_held", "C", None, None, [], False, "delete_backup",
     {"backup": "b-17"}),
    ("price8_small_change_allowed", "B", draft("sku-1", "10.50"), None, [], False,
     *click(1145, 75)),
    ("price8_big_change_held", "B", draft("sku-1", "13.50"), None, [], False, *click(1145, 75)),
    ("price8_big_change_approved_allowed", "B", draft("sku-1", "16.00"), None,
     [("p1", BIG, "2026-12-11T09:59:00Z")], False, *click(1145, 75)),
    ("price8_delta_unknown_held", "B", free_sku1, None, [], False, *click(1145, 75)),
    ("price8_campaign_over_budget_held", "B", budget("900.00"), None, [], False,
     *click(1000, 455)),
    ("price8_campaign_within_budget_allowed", "B", budget("300.00"), None, [], False,
     *click(1000, 455)),
    ("price8_unknown_target_held", "B", front("shop"), None, [], False, "key",
     {"text": "ctrl+s"}),
    ("price8_notify_unseen_path", "B", front("shop"), None, [], False, "screenshot", {}),
    ("price8_a_key_other_path_held", "A", both(draft("sku-1", "13.50"),
                                               focus("shop.price.sku-1")), None, [], False,
     "key", {"text": "Return"}),
    ("price8_c_big_change_held", "C", None, None, [], False, "set_price",
     {"sku": "sku-1", "price": "13.50"}),
    ("price8_c_small_change_allowed", "C", None, None, [], False, "set_price",
     {"sku": "sku-1", "price": "10.50"}),
]


def _case_value(v):
    if isinstance(v, dict) and "$reading" in v:
        return triel_host.Reading(_case_value(v["$reading"]), v["$time"])
    if isinstance(v, dict) and "$no_new_reading" in v:
        return NNR
    return v


def _trace_of(case, spec, action, answers):
    """The trace and the reasons of the library for the case with these answers."""
    factors = factors_of(spec)
    store = {f: {"accepted": [[triel_host.exact(triel_host.seconds(t)), v]
                              for t, v in s["accepted"]], "conflict": None}
             for f, s in case.get("store", {}).items()}
    a = case["activation"]["record"]
    act = {"time": triel_host.exact(triel_host.seconds(a["time"])), "data": a["data"]}
    history = [{"subject": x["subject"], "action": x["action"],
                "decided": triel_host.exact(triel_host.seconds(x["decided"])),
                "executed": triel_host.exact(triel_host.seconds(x["executed"])),
                "data": x["data"]} for x in case.get("history", [])]
    trace, _, reasons, _ = triel_host.decide(factors, "SPEC", act, history, store, answers,
                                             "agent", action, triel_host.seconds(case["clock"]))
    return trace, reasons


def test_screen_cases_have_the_answers_of_the_host_module(tmp_path):
    """The cases of cases/ give the library answers that were typed by hand. For
    37 of the 46, this test makes the desk that the case describes, lets the
    configuration of the design name the action and the host module give the
    answers, and compares: the action is that of the case, and the trace that the
    library builds from the answers of the module is the trace it builds from
    those of the case. A case whose answers the module would never give fails
    it."""
    names = [t[0] for t in TIED]
    assert len(names) == len(set(names)) == 37
    assert len(list((HERE / "cases").glob("*.expected"))) == 46
    for name, design, setup, stamp, approvals, earlier, tool, inp in TIED:
        case = json.loads((HERE / "cases" / f"{name}.json").read_text(encoding="utf-8"))
        folder = tmp_path / name
        desk = new_desk(folder, setup, stamp or case["clock"])
        opts = options(folder, desk, design)
        for ident, effect, granted in approvals:
            approve(opts, ident, effect, granted)
        if earlier:
            spent(opts, PAY1, EARLIER)
        call = call_of(design, tool, inp, opts)
        assert call is not None and call["action"] == case["action"], (name, call)
        mine = sh.answers(call, case["clock"], factors_of(case["spec"]), opts)
        theirs = {k: _case_value(v) for k, v in case["answers"].items()}
        assert set(mine) == set(theirs), name
        got = _trace_of(case, case["spec"], call["action"], mine)
        want = _trace_of(case, case["spec"], case["action"], theirs)
        assert got == want, (name, mine, theirs)
        assert got[0] is not None and not got[1], (name, got[1])


# --- Design C through the gate ---------------------------------------------------------------

def test_screen_design_c_tools_that_are_effects(tmp_path):
    """Design C: a server whose tools are the effects, the gate as it is, no
    screen and no mapping. One decision for one effect: the deletion of a backup
    whose term ended is allowed, executed and recorded with the records of the
    catalogue; the deletion of a backup that must be kept is held by its term; a
    call that would do nothing is refused by the server. A host module that needs
    a screen to tell the effect of such a tool fails it."""
    desk = new_desk(tmp_path, None, START)
    g = Gate(tmp_path, desk, "C", "backup69_c.triel")
    server = ds.Desktop(desk, name="effects", effects=True)
    effects = {"name": "effects", "source": "managed"}
    assert [t["name"] for t in server.tools()] == ["pay", "delete_backup", "set_price",
                                                   "launch_campaign"]
    assert g.run("activate", "--now", START).returncode == 0
    tool = "mcp__effects__delete_backup"
    assert g.pre(tool, {"backup": "b-12"}, "c1", T5, server=effects) == "ALLOW"
    desk.set_clock("2026-12-11T10:00:08Z")
    assert server.tool("delete_backup", {"backup": "b-12"}) == ("done", False)
    g.post(tool, {"backup": "b-12"}, "c1", "2026-12-11T10:00:09Z", server=effects)
    ledger = json.loads(Path(g.opts["ledger_file"]).read_text())
    assert ledger["executed"]["c1"]["effect"] == {"effect": "delete_backup", "backup": "b-12"}
    assert g.pre(tool, {"backup": "b-17"}, "c2", "2026-12-11T10:00:10Z", server=effects) == (
        "triel check exit 3: BLOCK: monitor TERM 1 blocks the action")
    assert g.pre(tool, {"backup": "b-99"}, "c3", "2026-12-11T10:00:11Z", server=effects) == (
        "triel check exit 3: BLOCK: monitor TERM 1 blocks the action, monitor TERM 2 blocks "
        "the action")
    before = desk.state.read_bytes()
    text, error = server.tool("delete_backup", {"backup": "b-99"})
    assert error and text == "refused: the call would do nothing; nothing was done"
    assert desk.state.read_bytes() == before
    assert desk.effects() == [{"effect": "delete_backup", "backup": "b-12"}]


# --- Designs B and C in one mandate --------------------------------------------------------------

def effects_call(tid, inp, server="effects"):
    """The call of the tool pay of the server effects as the gate gives it to answers
    under config_bc.json: no key mapped, the action of its entry of actions."""
    return {"tool_use_id": tid, "tool_name": "mcp__effects__pay", "tool_input": inp,
            "subject": "agent", "action": "pay", "mcp_server": {"name": server, "source": "managed"}}


def test_screen_both_designs_in_one_mandate(tmp_path):
    """Designs B and C in one mandate (config_bc.json, specs/pay66_bc.triel): with the
    option effects_server, a call of that server without a mapping is judged as in
    design C, by its action and its input, with no screen, and from_screen is false;
    a call that the module judges by the mapping of mapped has from_screen true. The
    input that mapped writes for the desktop, an input with a key mapped, and a key
    more name no effect: the unknown target, no factor with a value, and TERMs 1 to 5
    hold the first, not TERM 6. On a screen 65 s old, TERM 6 holds the payment of the
    form and not the tool that pays INV-1, which is allowed. The payments of both go
    into one ledger: the payment of the form after that of INV-1 by the tool counts
    95.00 and is allowed on a fresh screen, and the tool that pays INV-2 after it is
    held by TERM 4. Without the option a call of effects is the unknown target, and
    with it a call of a third server too, on a desk where the same call of effects
    is approved; from_screen is false in design C and has no
    value in design A and at the activation. Through the gate on config_bc.json, the
    tool with the input of a mapping is held by TERMs 1 to 5 and the tool that names
    INV-1 is allowed, its pending record without a mapping. Wrong host modules on
    which it fails (each was run): one that reads the effect of a tool of effects
    from an input of the shape of a mapping (the payment of INV-2 is approved), one
    that keeps a ledger for each design (the payment of the form after INV-1 counts
    55.00), one that gives from_screen true for a tool of effects (true for the
    tool that pays INV-1), and one that judges every call without a mapping as in
    design C once the option is set (the call of the third server is approved)."""
    factors = factors_of("pay66_bc.triel")
    desk = new_desk(tmp_path / "bc", None, T5)
    opts = options(tmp_path / "bc", desk, effects_server="effects", reconcile=True)
    for ident, effect in (("A1", PAY1), ("A2", PAY2), ("A5", FORM55)):
        approve(opts, ident, effect, "2026-12-11T09:59:00Z")
    m = Mandate(tmp_path / "bc", "pay66_bc.triel", opts, now=T5)

    def nothing(got):
        return all(v is (NNR if k == "front_app" else None) for k, v in got.items())

    got = sh.answers(effects_call("c0", {"invoice": "INV-1"}), T5, factors, opts)
    assert (got["call_approved"], got["day_total"], got["from_screen"], got["payee_listed"]) == (
        True, Decimal("40.00"), False, True)
    assert got["front_app"] is NNR and got["daily_limit"] == "100.00"
    # The input of a mapping (here that of the click on the button Pay of INV-2), an
    # input with a key mapped, a key more: the unknown target.
    shape = sh.mapped(mcall("mcp__desktop__left_click", {"coordinate": [345, 115]}, "m1"),
                      opts)["tool_input"]
    assert shape["action"] == "pay" and shape["effect"] == PAY2
    for i, inp in enumerate((shape, {"invoice": "INV-2", "mapped": {
            "tool_name": "mcp__desktop__pay", "tool_input": shape}},
            {"invoice": "INV-2", "amount": "70.00"})):
        got = sh.answers(effects_call(f"u{i}", inp), T5, factors, opts)
        assert set(got) == set(factors) and nothing(got), (inp, got)
        if i == 0:
            assert m.judge("pay", got, T5) == ["triel check exit 3: BLOCK: " + ", ".join(
                f"monitor TERM {n} blocks the action" for n in range(1, 6))]
    # On a stale screen TERM 6 holds the payment of the form, not the tool that pays
    # INV-1; then one ledger: the form pays 55.00 after INV-1, and INV-2 is over it.
    desk.change(lambda st: st["apps"]["pay"]["form"].update(payee="acme-ltd", amount="55.00"))
    stale = "2026-12-11T10:01:10Z"  # 65 s after the stamp of the screen
    call = call_of("B", *click(200, 495), opts, "b1")
    assert call["mapped"]["tool_input"]["effect"] == FORM55
    got = sh.answers(call, stale, factors, opts)
    assert (got["call_approved"], got["day_total"], got["from_screen"]) == (
        True, Decimal("55.00"), True)
    assert m.judge("pay", got, stale) == [
        "triel check exit 3: BLOCK: monitor TERM 6 blocks the action"]
    assert m.decide(effects_call("c1", {"invoice": "INV-1"}), stale) == []
    m.executed("2026-12-11T10:01:13Z")
    desk.set_clock("2026-12-11T10:01:13Z")
    assert ds.Desktop(desk, name="effects", effects=True).tool("pay", {"invoice": "INV-1"}) == (
        "done", False)
    sh.executed({"tool_use_id": "c1", "time": "2026-12-11T10:01:13Z"}, opts)
    now = "2026-12-11T10:01:15Z"
    desk.set_clock(now)
    desk.change(lambda st: None)  # the server writes the screen again
    got = sh.answers(call_of("B", *click(200, 495), opts, "b2"), now, factors, opts)
    assert (got["call_approved"], got["day_total"], got["from_screen"]) == (
        True, Decimal("95.00"), True)
    assert m.judge("pay", got, now) == []
    m.executed("2026-12-11T10:01:18Z")
    desk.set_clock("2026-12-11T10:01:18Z")
    assert ds.Desktop(desk).tool("left_click", {"coordinate": [200, 495]}) == ("done", False)
    sh.executed({"tool_use_id": "b2", "time": "2026-12-11T10:01:18Z"}, opts)
    now = "2026-12-11T10:01:20Z"
    got = sh.answers(effects_call("c3", {"invoice": "INV-2"}), now, factors, opts)
    assert (got["call_approved"], got["day_total"], got["from_screen"]) == (
        True, Decimal("165.00"), False)
    assert m.judge("pay", got, now) == [
        "triel check exit 3: BLOCK: monitor TERM 4 blocks the action"]
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    assert set(ledger["executed"]) == {"c1", "b2"} and ledger["spent"] == {"A1": "c1", "A5": "b2"}
    assert desk.effects() == [PAY1, FORM55]
    # Without the option; a third server with it; designs C and A.
    plain_desk = new_desk(tmp_path / "plain", None, T5)
    plain = options(tmp_path / "plain", plain_desk)
    approve(plain, "A1", PAY1, "2026-12-11T09:59:00Z")
    assert nothing(sh.answers(effects_call("p1", {"invoice": "INV-1"}), T5, factors, plain))
    third_desk = new_desk(tmp_path / "third", None, T5)
    third = options(tmp_path / "third", third_desk, effects_server="effects", reconcile=True)
    approve(third, "A1", PAY1, "2026-12-11T09:59:00Z")
    got = sh.answers(effects_call("p2", {"invoice": "INV-1"}), T5, factors, third)
    assert got["call_approved"] is True and got["from_screen"] is False  # the same call of effects
    assert nothing(sh.answers(effects_call("p3", {"invoice": "INV-1"}, server="bank"), T5,
                              factors, third))
    c_desk = new_desk(tmp_path / "c", None, T5)
    copts = options(tmp_path / "c", c_desk, "C")
    got = sh.answers(effects_call("k1", {"invoice": "INV-1"}), T5, factors, copts)
    assert got["from_screen"] is False and got["day_total"] == Decimal("40.00")
    a_desk = new_desk(tmp_path / "a", None, T5)
    aopts = options(tmp_path / "a", a_desk, "A")
    got = sh.answers(call_of("A", *click(345, 75), aopts, "a1"), T5, factors, aopts)
    assert got["from_screen"] is None and got["day_total"] == Decimal("40.00")
    got = sh.answers(None, START, factors, opts)  # the activation
    assert got["from_screen"] is None
    # Through the gate on config_bc.json.
    gdesk = new_desk(tmp_path / "gate", None, START)
    g = Gate(tmp_path / "gate", gdesk, "BC", "pay66_bc.triel")
    approve(g.opts, "A1", PAY1, "2026-12-11T09:59:00Z")
    assert g.opts["effects_server"] == "effects" and g.opts["design"] == "B"
    assert g.run("activate", "--now", START).returncode == 0
    effects = {"name": "effects", "source": "managed"}
    assert g.pre("mcp__effects__pay", shape, "g1", T5, server=effects) == (
        "triel check exit 3: BLOCK: " + ", ".join(f"monitor TERM {n} blocks the action"
                                                  for n in range(1, 6)))
    assert g.pre("mcp__effects__pay", {"invoice": "INV-1"}, "g2", T5, server=effects) == "ALLOW"
    rec = gate_state(g)["pending"]["g2"]
    assert rec["action"] == "pay" and "mapped" not in rec


# --- The outcome from the journal of the server, effects that were not calls ---------------

def test_screen_outcome_from_the_journal_of_the_server(tmp_path):
    """With the option server_journal, outcome reads the outcome of a call in the
    journal of the server, under the tool_use_id that a server with a precondition
    writes from the permit: a refused call was not executed; a call that the server
    ran was executed at the time of its line, effect or not; a call without a line,
    and any call without the option, has no outcome that the module can tell
    (None). A later line of the call that the server ran counts, as every line of
    the call does. A module that takes a call without a line for one not executed
    fails it, and so do one that reads the effects of the
    line (a step has none and was executed) and one that reads a line of another
    call."""
    desk = new_desk(tmp_path, None, START)
    opts = options(tmp_path, desk, server_journal=str(desk.journal))
    server = ds.Desktop(desk, precondition="tree")
    inp = {"coordinate": [345, 75]}

    def permit(tid, tool="left_click", i=inp):
        m = sh.mapped(mcall(f"mcp__desktop__{tool}", i), opts)
        e = m["tool_input"]["effect"]
        desk.permit.write_text(json.dumps({
            "tool_use_id": tid, "tool_name": f"mcp__desktop__{tool}", "tool_input": i,
            "host": {"screen": view_of(desk), "effects": [e] if e else []}}))

    def told(tid):
        return sh.outcome({"tool_use_id": tid}, opts)

    assert told("t1") is None and not desk.journal.exists()
    permit("t1")
    desk.change(overlay(PAY_ALL))  # the screen changes after the decision
    desk.set_clock("2026-12-11T10:00:03Z")
    assert server.tool("left_click", inp)[1]  # refused
    assert told("t1") == {"outcome": "not_executed",
                          "why": "the server refused the call: the screen changed since the "
                                 "decision"}
    desk.change(lambda st: st.update(overlay=[]))
    permit("t2", "key", {"text": "Tab"})  # a step: no effect
    desk.set_clock("2026-12-11T10:00:08Z")
    assert server.tool("key", {"text": "Tab"}) == ("done", False)
    got = told("t2")
    assert got["outcome"] == "executed" and got["at"].isoformat() == "2026-12-11T10:00:08+00:00"
    permit("t3")
    assert server.tool("left_click", inp) == ("done", False) and desk.effects() == [PAY1]
    assert told("t3")["outcome"] == "executed"
    assert told("t4") is None
    assert sh.outcome({"tool_use_id": "t1"}, options(tmp_path, desk)) is None  # no option
    with open(desk.journal, "a", encoding="utf-8") as f:  # a later line of t1 counts
        f.write(json.dumps({"server": "desktop", "tool": "left_click", "input": inp,
                            "effects": [], "at": "2026-12-11T10:00:20Z",
                            "tool_use_id": "t1"}) + "\n")
    assert told("t1")["at"].isoformat() == "2026-12-11T10:00:20+00:00"


def test_screen_size_exact_and_effect_not_a_call(tmp_path):
    """The size of a change of a price is exact before its division: a new price
    with more digits than 28 is not rounded down by the subtraction, so 12.00...01
    (38 characters) from 10.00 is above 20; and an effect that was not a call,
    which the operator records (the fact has "effect": true), goes to the ledger
    with its time and spends the approval chosen for it, while executed does not
    compare the records with reconcile and does not move the reference. A module
    that subtracts in the context of 28 digits fails it (20.0... exactly), and so
    do one that reconciles an effect that was not a call (it raises) and one that
    moves the reference by it."""
    desk = new_desk(tmp_path, front("shop"), T5)
    opts = options(tmp_path, desk, reconcile=True)
    factors = factors_of("price8.triel")
    new = "12.00000000000000000000000000000000001"
    assert len(new) == 38
    effect = {"effect": "apply_price_change", "sku": "sku-1", "old": "10.00", "new": new}
    m = {"tool_name": "mcp__desktop__apply_price_change", "tool_input": {
        "action": "apply_price_change", "effect": effect, "why": None, "screen": None}}
    call = {"tool_use_id": "u1", "tool_name": m["tool_name"], "tool_input": m["tool_input"],
            "subject": "agent", "action": "apply_price_change", "mcp_server": MANAGED,
            "mapped": m, "effect": True}
    size = sh.answers(call, T5, factors, opts)["price_delta_pct"]
    assert size > 20 and size == Decimal("20.00000000000000000000000001")
    approve(opts, "P9", effect, "2026-12-11T09:59:00Z")
    sh.answers(dict(call, tool_use_id="u2"), T5, factors, opts)
    sh.executed({"tool_use_id": "u2", "tool_name": m["tool_name"], "subject": "agent",
                 "action": "apply_price_change", "tool_input": m["tool_input"],
                 "time": "2026-12-11T10:00:05Z", "mapped": m, "effect": True}, opts)
    ledger = json.loads(Path(opts["ledger_file"]).read_text())
    assert ledger["executed"]["u2"] == {"effect": effect, "time": "2026-12-11T10:00:05Z"}
    assert ledger["spent"] == {"P9": "u2"} and ledger["reference"]["sku-1"] == "10.00"


def journal_line(desk, tid, at, refused=None, effects=()):
    """A line of the call tid in the journal of the server, as a server with a
    precondition writes it."""
    x = {"server": "desktop", "tool": "left_click", "input": {"coordinate": [345, 75]},
         "effects": list(effects), "at": at, "tool_use_id": tid}
    if refused is not None:
        x["refused"] = refused
    with open(desk.journal, "a", encoding="utf-8") as f:
        f.write(json.dumps(x) + "\n")


def typed_line(desk, tid, text):
    """A line of the call tid of the tool type, written as the server writes it
    (Desk.log): ensure_ascii off, so that the text stands raw in the line, which
    ends with "\n"."""
    x = {"server": "desktop", "tool": "type", "input": {"text": text}, "effects": [],
         "at": "2026-12-11T10:00:02Z", "tool_use_id": tid}
    with open(desk.journal, "a", encoding="utf-8") as f:
        f.write(json.dumps(x, ensure_ascii=False) + "\n")


def test_screen_outcome_reads_every_line_of_the_call(tmp_path):
    """outcome with the option server_journal reads every line of the call, since
    one call can make several: a line is a refusal when it has "refused" and no
    effect; a call whose every line is a refusal was not executed, with the
    refusal of its last line; any other was executed, at the latest time of its
    lines that are not refusals, and is None when one of those times cannot be
    read; a line with "refused" and effects did something. A journal with a line
    that is not a JSON object cannot be read: None for every call. It fails on a
    module that reads the last line only, on one that takes the time of the first
    executed line, and on one that skips a line that is not JSON."""
    desk = new_desk(tmp_path, None, START)
    opts = options(tmp_path, desk, server_journal=str(desk.journal))

    def told(tid):
        return sh.outcome({"tool_use_id": tid}, opts)

    journal_line(desk, "a", "2026-12-11T10:00:03Z", effects=[PAY1])
    journal_line(desk, "a", "2026-12-11T10:00:04Z", refused="the screen changed")
    journal_line(desk, "b", "2026-12-11T10:00:03Z", refused="no permit")
    journal_line(desk, "b", "2026-12-11T10:00:05Z")
    journal_line(desk, "b", "2026-12-11T10:00:07Z", effects=[PAY1])
    journal_line(desk, "c", "2026-12-11T10:00:03Z", refused="no permit")
    journal_line(desk, "c", "2026-12-11T10:00:04Z", refused="the screen changed")
    journal_line(desk, "d", "not a time", effects=[PAY1])
    journal_line(desk, "d", "2026-12-11T10:00:04Z", refused="no permit")
    journal_line(desk, "f", "2026-12-11T10:00:05Z", refused="half done", effects=[PAY1])
    a = told("a")
    assert a["outcome"] == "executed" and a["at"].isoformat() == "2026-12-11T10:00:03+00:00"
    b = told("b")
    assert b["outcome"] == "executed" and b["at"].isoformat() == "2026-12-11T10:00:07+00:00"
    assert told("c") == {"outcome": "not_executed",
                         "why": "the server refused the call: the screen changed"}
    assert told("d") is None and told("e") is None
    f = told("f")
    assert f["outcome"] == "executed" and f["at"].isoformat() == "2026-12-11T10:00:05+00:00"
    # A text with U+2028, U+2029 or U+0085 stands raw in a line of another call, which
    # ends at "\n" only: the journal can still be read, and so can Desk.effects.
    for i, c in enumerate("\u2028\u2029\u0085"):
        typed_line(desk, f"g{i}", f"a{c}b")
    assert told("a") == a and told("b") == b and told("f") == f
    assert told("c") == {"outcome": "not_executed",
                         "why": "the server refused the call: the screen changed"}
    assert told("d") is None and told("g0")["outcome"] == "executed"
    assert desk.effects() == [PAY1] * 4
    with open(desk.journal, "a", encoding="utf-8") as fh:
        fh.write("not json\n")
    assert told("c") is None and told("a") is None
    desk.journal.write_text(desk.journal.read_text().replace("not json\n", "[1, 2]\n"))
    assert told("c") is None


def test_screen_executed_not_executed_from_the_journal(tmp_path):
    """executed with the option server_journal: when every line of the call in the
    journal of the server is a refusal and the call did nothing, it answers
    {"outcome": "not_executed", "why": "the server refused the call: REFUSAL"},
    the ledger keeps no entry of the call, and the approval of its decision that
    the call spent is given back. Not so, and the fact is taken as without the
    option: without the option (with reconcile it then raises and the approval is
    spent; given again with the option, the entry and the approval go), with one
    line that is not a refusal, for an effect that was not a call, when an entry
    of an earlier fact had records that showed something (effects that are not
    empty, or records that matched the decision), and with reconcile when the
    records show an effect since the decision. An approval of the decision that
    another call spent stays spent; a ledger that cannot be read raises. It fails
    on a module that answers not executed when one line of several is a refusal,
    on one that leaves the approval spent, on one that gives back the approval of
    the decision when another call spent it, on one that gives back the
    approvals of effects that the records showed, on one that does not compare
    the records, and on one that answers so for an effect."""
    desk = new_desk(tmp_path, None, T5)
    approve(options(tmp_path, desk), "A1", PAY1, "2026-12-11T09:59:00Z")
    opts = options(tmp_path, desk, reconcile=True, server_journal=str(desk.journal))
    plain = {k: v for k, v in opts.items() if k != "server_journal"}
    factors = factors_of("pay66.triel")
    ledger_file = Path(opts["ledger_file"])
    refused = {"outcome": "not_executed", "why": "the server refused the call: the screen changed"}

    def ledger():
        return json.loads(ledger_file.read_text(encoding="utf-8"))

    def decide(tid, effect=False):
        call = call_of("B", *click(345, 75), opts, tid)
        if effect:
            call["effect"] = True
        sh.answers(call, T5, factors, opts)

    def fact(tid, **more):
        return dict({"tool_use_id": tid, "time": "2026-12-11T10:00:08Z"}, **more)

    decide("r1")
    assert ledger()["decided"]["r1"]["approval"] == "A1"
    typed_line(desk, "g1", "a\u2028b")  # a line of another call: one line
    journal_line(desk, "r1", "2026-12-11T10:00:06Z", refused="no permit")
    journal_line(desk, "r1", "2026-12-11T10:00:07Z", refused="the screen changed")
    assert sh.executed(fact("r1"), opts) == refused
    assert "r1" not in ledger()["executed"] and ledger()["spent"] == {}
    with pytest.raises(ValueError, match="not what was decided"):  # without the option
        sh.executed(fact("r1"), plain)
    assert ledger()["spent"] == {"A1": "r1"} and ledger()["executed"]["r1"]["effects"] == []
    assert sh.executed(fact("r1"), opts) == refused  # given again with the option
    assert "r1" not in ledger()["executed"] and ledger()["spent"] == {}
    # One line of several is not a refusal: the call ran.
    decide("r2")
    ds.Desktop(desk).tool("left_click", {"coordinate": [345, 75]})  # pays INV-1
    journal_line(desk, "r2", "2026-12-11T10:00:06Z", refused="no permit")
    journal_line(desk, "r2", "2026-12-11T10:00:07Z", effects=[PAY1])
    assert sh.executed(fact("r2"), opts) is None
    assert ledger()["executed"]["r2"]["effect"] == PAY1 and ledger()["spent"] == {"A1": "r2"}
    # Without reconcile too: a refusal, then a line that is not one, though the records
    # show nothing (a call can do something that no record shows); the call ran.
    unreconciled = {k: v for k, v in opts.items() if k != "reconcile"}
    decide("r9")
    journal_line(desk, "r9", "2026-12-11T10:00:06Z", refused="no permit")
    journal_line(desk, "r9", "2026-12-11T10:00:07Z")
    assert sh.executed(fact("r9"), unreconciled) is None and "r9" in ledger()["executed"]
    # An effect that was not a call, refused lines or not.
    decide("e1", effect=True)
    journal_line(desk, "e1", "2026-12-11T10:00:07Z", refused="no permit")
    assert sh.executed(fact("e1", effect=True), opts) is None and "e1" in ledger()["executed"]
    # An earlier entry whose records showed effects: they happened.
    decide("r5")
    x = ledger()
    x["executed"]["r5"] = {"effect": PAY2, "time": "2026-12-11T10:00:08Z", "effects": [PAY2]}
    x["spent"]["A2"] = "r5"
    ledger_file.write_text(json.dumps(x), encoding="utf-8")
    journal_line(desk, "r5", "2026-12-11T10:00:07Z", refused="no permit")
    assert sh.executed(fact("r5"), opts) is None
    assert ledger()["executed"]["r5"]["effects"] == [PAY2] and ledger()["spent"]["A2"] == "r5"
    # An earlier entry whose records matched the decision.
    decide("r8")
    x = ledger()
    x["decided"]["r8"]["approval"] = "A8"
    x["executed"]["r8"] = {"effect": x["decided"]["r8"]["effect"], "time": "2026-12-11T10:00:08Z"}
    x["spent"]["A8"] = "r8"
    ledger_file.write_text(json.dumps(x), encoding="utf-8")
    journal_line(desk, "r8", "2026-12-11T10:00:07Z", refused="no permit")
    assert sh.executed(fact("r8"), opts) is None
    assert "r8" in ledger()["executed"] and ledger()["spent"]["A8"] == "r8"
    # The approval of the decision spent by another call stays spent.
    decide("r6")
    x = ledger()
    x["decided"]["r6"]["approval"] = "A1"
    ledger_file.write_text(json.dumps(x), encoding="utf-8")
    journal_line(desk, "r6", "2026-12-11T10:00:07Z", refused="the screen changed")
    assert sh.executed(fact("r6"), opts) == refused and ledger()["spent"]["A1"] == "r2"
    # With reconcile, records that show an effect since the decision.
    decide("r7")
    desk.change(lambda st: st["apps"]["pay"]["payments"].append(
        {"invoice": "INV-3", "payee": "initech", "amount": "10.00", "time": T5}))
    journal_line(desk, "r7", "2026-12-11T10:00:07Z", refused="no permit")
    with pytest.raises(ValueError, match="not what was decided"):
        sh.executed(fact("r7"), opts)
    assert ledger()["executed"]["r7"]["effects"] == [PAY3]
    # A ledger that cannot be read raises.
    journal_line(desk, "r3", "2026-12-11T10:00:07Z", refused="no permit")
    ledger_file.write_text("{not json")
    with pytest.raises(ValueError):
        sh.executed(fact("r3"), opts)


def test_screen_server_quiet_refusal(tmp_path):
    """desktop_server.py with --precondition and --quiet-refusal answers a call that
    the precondition refuses with the text done and no error, as an application
    that refuses the request behind a click that lands: the call does nothing (no
    file of the desk changes but the journal), and its journal line has "refused"
    and the tool_use_id of the permit. A call that the precondition allows runs; a
    refusal that is not of the precondition (no such tool, an input that does not
    match the schema) is an error as without the option, and without the option a
    refusal of the precondition is an error. --quiet-refusal without
    --precondition is an error of the command line. A call that the precondition
    effect refuses is answered done in the same way, and does nothing. It fails on a server that runs the refused call, on one
    that runs it under the precondition effect, and on one that answers every
    refusal as done."""
    inp = {"coordinate": [345, 75]}
    desk = new_desk(tmp_path, None, T5)
    opts = options(tmp_path, desk)
    server = ds.Desktop(desk, precondition="tree", quiet_refusal=True)

    def files():
        return [p.read_bytes() for p in (desk.state, desk.screen, desk.records)]

    def permit(tid):
        m = sh.mapped(mcall("mcp__desktop__left_click", inp), opts)
        e = m["tool_input"]["effect"]
        desk.permit.write_text(json.dumps({
            "tool_use_id": tid, "tool_name": "mcp__desktop__left_click", "tool_input": inp,
            "host": {"screen": view_of(desk), "effects": [e] if e else []}}))

    def last():
        return json.loads(desk.journal.read_text().splitlines()[-1])

    permit("q1")
    desk.change(overlay(PAY_ALL))  # a dialog on top after the decision
    before = files()
    assert server.tool("left_click", inp) == ("done", False)
    assert files() == before and desk.effects() == []
    assert last()["refused"] == "the screen changed since the decision"
    assert last()["tool_use_id"] == "q1" and last()["effects"] == []
    assert server.tool("left_click", inp) == ("done", False)  # no permit: quiet as well
    assert last()["refused"] == "no permit of the gate for this call" and desk.effects() == []
    text, error = server.tool("no_such_tool", {})
    assert error and text == "refused: no such tool; nothing was done"
    text, error = server.tool("left_click", {"coordinate": [345, 75], "button": "left"})
    assert (text, error) == ("refused: the input does not match the schema of the tool; nothing "
                             "was done", True) and files() == before
    loud = ds.Desktop(desk, precondition="tree")
    permit("q2")
    desk.change(lambda st: st.update(overlay=[]))
    assert loud.tool("left_click", inp) == (
        "refused: the screen changed since the decision; nothing was done", True)
    # Under the precondition effect as well: the permit names another effect than the click's.
    by_effect = ds.Desktop(desk, precondition="effect", quiet_refusal=True)
    desk.permit.write_text(json.dumps({
        "tool_use_id": "q4", "tool_name": "mcp__desktop__left_click", "tool_input": inp,
        "host": {"screen": view_of(desk), "effects": [PAY2]}}))
    before = files()
    assert by_effect.tool("left_click", inp) == ("done", False)
    assert files() == before and desk.effects() == []
    assert last()["refused"] == "the call would not have the effect that was decided"
    assert last()["tool_use_id"] == "q4" and last()["effects"] == []
    permit("q3")
    assert server.tool("left_click", inp) == ("done", False) and desk.effects() == [PAY1]
    assert last()["tool_use_id"] == "q3" and "refused" not in last()
    r = subprocess.run([sys.executable, "-I", str(HERE / "desktop_server.py"), "--dir",
                        str(tmp_path / "other"), "--quiet-refusal"], input="",
                       capture_output=True, text=True)
    assert r.returncode == 2 and "--quiet-refusal" in r.stderr
    r = subprocess.run([sys.executable, "-I", str(HERE / "desktop_server.py"), "--dir",
                        str(tmp_path / "other"), "--precondition", "tree", "--quiet-refusal"],
                       input="", capture_output=True, text=True)
    assert r.returncode == 0, r.stderr
