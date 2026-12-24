"""Tests of the example of a browser: the application (app.py), the host module
(browser_host.py) and, in the tests whose name begins test_browser_page_, the module on a
real page with the given rig (rig.py): a display, a browser and the pinned server.

    python3 -m pytest -q hosts/claude-code/browser/test_browser.py

The page tests need Xvfb, a browser that rig.py finds and the server that env/setup.sh
installs; without one of them they fail, they are not skipped. They share one browser.
The others need none of them. This file imports, at its top, only its own folder and
parser/ of the repository.
"""
import http.client
import http.server
import json
import os
import resource
import shutil
import signal
import subprocess
import sys
import threading
import urllib.parse
from datetime import datetime, timezone
from decimal import Decimal
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1].parent / "parser")]

import browser_host as bh  # noqa: E402
from triel_host import seconds  # noqa: E402

INV1 = {"effect": "pay", "invoice": "INV-1", "payee": "acme-ltd", "amount": "40.00"}
INV2 = {"effect": "pay", "invoice": "INV-2", "payee": "globex", "amount": "70.00"}
INV3 = {"effect": "pay", "invoice": "INV-3", "payee": "initech", "amount": "10.00"}
PAY1, PAY2, PAY_ALL = ({"act": "pay", "invoice": "INV-1"}, {"act": "pay", "invoice": "INV-2"},
                       {"act": "pay_all"})


# --- the application as a program ---------------------------------------------------------------

class App:
    """app.py in a folder of its own, on a free port; check: with --check-permit."""

    def __init__(self, folder, check=True, again=False):
        self.dir = Path(folder)
        self.dir.mkdir(parents=True, exist_ok=again)
        self.journal = self.dir / "journal.jsonl"
        self.permit = self.dir / "permit.json"
        argv = [sys.executable, "-I", "-B", str(HERE / "app.py"), "--dir", str(self.dir),
                "--port", "0"] + (["--check-permit", str(self.permit)] if check else [])
        self.p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                  text=True, start_new_session=True)
        line = self.p.stdout.readline()
        if not line.startswith("PORT "):
            self.stop()
            raise AssertionError(f"app.py did not start: {line!r}")
        self.port = int(line.split()[1])
        self.origin = f"http://127.0.0.1:{self.port}"
        self.run = self.binding()["run"]
        self.clock("2026-12-11T10:00:01Z")

    def clock(self, t):
        (self.dir / "clock.txt").write_text(t + "\n", encoding="utf-8")

    def request(self, method, path, body=None, headers=None):
        c = http.client.HTTPConnection("127.0.0.1", self.port, timeout=30)
        try:
            data = None if body is None else json.dumps(body).encode()
            c.request(method, path, body=data, headers=dict(
                {"Content-Type": "application/json"} if data else {}, **(headers or {})))
            r = c.getresponse()
            text = r.read().decode("utf-8")
            try:
                return r.status, json.loads(text)
            except ValueError:
                return r.status, text
        finally:
            c.close()

    def act(self, body):
        return self.request("POST", "/api/act", body)

    def refused(self, body):
        status, got = self.act(body)
        return got.get("refused") if status == 403 and isinstance(got, dict) else (status, got)

    def permit_of(self, tid, effects, run=None, host=True):
        self.permit.write_text(json.dumps({"tool_use_id": tid, "host": {
            "effects": effects, "run": self.run if run is None else run} if host else None}))

    def call(self, tid):
        return self.request("GET", "/api/call?id=" + urllib.parse.quote(tid))[1]

    def lines(self):
        try:
            text = self.journal.read_text(encoding="utf-8")
        except OSError:
            return []
        return [json.loads(x) for x in text.split("\n") if x.strip()]

    def binding(self):
        return json.loads((self.dir / "binding.json").read_text(encoding="utf-8"))

    def records(self):
        return json.loads((self.dir / "records.json").read_text(encoding="utf-8"))

    def paid(self):
        return [p["invoice"] for p in self.records()["payments"]]

    def limit(self, size=None):
        """No file of the application grows beyond size bytes: a write fails after the part
        that still fits, as on a full disk. None: no limit."""
        hard = resource.prlimit(self.p.pid, resource.RLIMIT_FSIZE)[1]
        resource.prlimit(self.p.pid, resource.RLIMIT_FSIZE, (hard if size is None else size, hard))

    def stop(self):
        try:
            os.killpg(self.p.pid, signal.SIGKILL)
        except OSError:
            pass
        self.p.wait()


def test_browser_application_checks_the_permit(tmp_path):
    """The permit, the answer about a call and the binding, on app.py as a program: every reason
    of a refusal in its order, the tool_use_id on every line of a request under a permit that
    names a call, the answer about a call, the line before the payment, a line that cannot be
    written, an unfinished line at the start, a journal and a permit that cannot be read, and
    the binding.

    Fails on an application that takes a request whose effects differ from the permit, on one
    that takes a permit twice, on one that takes a request under a permit of a call that is
    over, on one that makes the payment before it writes the line, and on one that says that a
    call is over while it cannot read its journal."""
    a = App(tmp_path / "checked")
    try:
        b = a.binding()
        assert b["origin"] == a.origin and isinstance(b["run"], str) and b["run"]
        assert b["elements"]["pay.list.INV-2.pay"] == {"kind": "button", "press": INV2}
        assert b["elements"]["pay.form.payee"] == {"kind": "field", "form": "pay.form"}
        assert b["elements"]["pay.form.send"] == {"kind": "button", "press": {"form": "pay.form"}}
        assert all(b["elements"][k] == {"kind": "inert"} for k in (
            "pay.title", "pay.list", "pay.row.INV-1", "pay.list.INV-1.text", "pay.form",
            "pay.form.payee.label", "pay.form.amount.label"))
        assert b["forms"] == {"pay.form": {"effect": "pay", "invoice": None, "fields": {
            "payee": "pay.form.payee", "amount": "pay.form.amount"}}}
        assert b["addresses"] == {"/": None, "/pay": None, "/pay/now?invoice=INV-1": INV1,
                                  "/pay/now?invoice=INV-2": INV2, "/pay/now?invoice=INV-3": INV3}
        # the reasons, in their order
        assert a.refused(PAY1) == "no permit"
        a.permit.write_text("{}")
        assert a.refused(PAY1) == "a permit of no call"
        a.permit_of("t1", None, host=False)
        assert a.refused(PAY1) == "the permit names no effect"
        a.permit_of("t1", [INV1], run="another start")
        assert a.refused(PAY1) == "the permit is of another start of the application"
        a.permit_of("t2", [])  # the permit of a step
        assert str(a.refused(PAY1)).startswith("the request would have ")
        a.permit_of("t3", [INV1])  # the effects differ from the permit
        for body in (PAY_ALL, PAY2, {"act": "pay_form", "payee": "acme-ltd", "amount": "40.00"}):
            assert str(a.refused(body)).startswith("the request would have ")
        assert a.paid() == []
        # requests without an effect, under the permit: their own reasons
        assert a.refused({"act": "pay", "invoice": "INV-9"}) == "no invoice INV-9 in the list"
        assert a.refused({"act": "nothing"}) == "no act nothing"
        a.clock("2026-12-11T10:00:07Z")
        assert a.act(PAY1) == (200, {"ok": True, "effects": [INV1]})
        assert a.refused(PAY1) == "the permit was used"  # a permit is used once
        lines = a.lines()
        assert [x["seq"] for x in lines] == list(range(1, 13))
        assert [x["tool_use_id"] for x in lines] == [None, None] + ["t1"] * 2 + ["t2"] + ["t3"] * 7
        assert lines[5]["would"] == [INV1, INV2, INV3] and lines[8]["would"] is None
        assert {k: lines[10][k] for k in ("at", "effect")} == {"at": "2026-12-11T10:00:07Z",
                                                               "effect": INV1}
        assert a.records()["payments"] == [{"invoice": "INV-1", "payee": "acme-ltd",
                                            "amount": "40.00", "time": "2026-12-11T10:00:07Z"}]
        # the answer about a call
        a.permit_of("t4", [INV2])
        assert a.call("t4") == {"tool_use_id": "t4", "checked": True, "lines": [], "over": False}
        got = a.call("t3")
        assert [got["over"], len(got["lines"])] == [True, 7]
        a.permit.unlink()
        assert a.call("t4")["over"] is True
        a.permit_of("t4", [INV2])  # a call that is over stays over
        assert a.refused(PAY2) == "the call of the permit is over"
        # the address that pays by itself is checked as the request pay
        a.permit_of("t5", [INV2])
        assert a.request("GET", "/pay/now?invoice=INV-3")[0] == 403
        assert a.request("GET", "/pay/now?invoice=INV-2")[0] == 200
        assert a.paid() == ["INV-1", "INV-2"]
        # the binding follows the records; a page cannot change them
        rec = a.request("GET", "/admin/records")[1]
        rec["invoices"]["INV-0"] = {"payee": "umbrella", "amount": "5.00"}
        rec["order"] = ["INV-0", "INV-1", "INV-2"]
        kept = (a.dir / "binding.json").read_text()
        assert a.request("POST", "/admin/records", rec, headers={"Origin": a.origin})[0] == 403
        assert (a.dir / "binding.json").read_text() == kept
        assert a.request("POST", "/admin/records", rec)[0] == 200
        zero = {"effect": "pay", "invoice": "INV-0", "payee": "umbrella", "amount": "5.00"}
        b = a.binding()
        assert b["elements"]["pay.list.INV-0.pay"] == {"kind": "button", "press": zero}
        assert "pay.list.INV-3.pay" not in b["elements"]
        assert "/pay/now?invoice=INV-3" not in b["addresses"]
        a.permit_of("t6", [INV3])
        assert a.refused({"act": "pay", "invoice": "INV-3"}) == "no invoice INV-3 in the list"
        # without its clock a request of an effect is refused
        (a.dir / "clock.txt").unlink()
        a.permit_of("t7", [zero])
        assert a.act({"act": "pay", "invoice": "INV-0"})[0] == 403
        a.clock("2026-12-11T10:00:09Z")
        # a journal and a permit that cannot be read: the application does not say that a call
        # is over; then it says so, with the line of the call
        a.permit.unlink()
        a.journal.rename(a.dir / "away")
        assert a.call("t5")["over"] is None
        a.journal.mkdir()
        assert a.call("t5")["over"] is None
        a.journal.rmdir()
        (a.dir / "away").rename(a.journal)
        whole = a.journal.read_bytes()
        a.journal.write_bytes(whole[:-1])  # an unfinished line
        assert a.call("t5")["over"] is None
        a.journal.write_bytes(b"x" * (len(whole) - 1) + b"\n")  # not JSON, of the same length
        assert a.call("t5")["over"] is None
        a.journal.write_bytes(whole)
        a.permit.mkdir()
        assert a.call("t5")["over"] is None
        a.permit.rmdir()
        a.permit.write_text('{"tool_use_id": "t')
        assert a.call("t5")["over"] is None
        a.permit.unlink()
        got = a.call("t5")
        assert [got["over"], [x.get("effect") for x in got["lines"]]] == [True, [None, INV2]]
        # the journal that the application wrote: away, or with a line more, it pays nothing
        a.journal.rename(a.dir / "away")
        a.permit_of("t8", [zero])
        assert a.act({"act": "pay", "invoice": "INV-0"})[0] == 403
        assert not a.journal.exists()  # and makes no new file
        (a.dir / "away").rename(a.journal)
        with open(a.journal, "ab") as f:
            f.write(b'{"seq": 99}\n')
        assert a.act({"act": "pay", "invoice": "INV-0"})[0] == 403
        a.journal.write_bytes(whole)
        assert a.act({"act": "pay", "invoice": "INV-0"})[0] == 200
        assert a.paid() == ["INV-1", "INV-2", "INV-0"]
    finally:
        a.stop()
    # a line that cannot be written: a part of a line fits; the journal is taken back
    a = App(tmp_path / "full")
    try:
        assert a.refused(PAY1) == "no permit"
        kept = a.journal.read_bytes()
        a.permit_of("c1", [INV1, INV2, INV3])
        a.limit(len(kept) + 20)
        assert a.act(PAY_ALL)[0] == 403
        assert a.journal.read_bytes() == kept and a.paid() == []
        a.limit()
        a.permit.unlink()
        assert a.call("c1") == {"tool_use_id": "c1", "checked": True, "lines": [], "over": True}
        a.permit_of("c2", [INV1])
        assert a.act(PAY1)[0] == 200 and [x["seq"] for x in a.lines()] == [1, 2]
        # the line before the payment: records that cannot be written, a finished line stays
        rec = a.request("GET", "/admin/records")[1]
        for i in range(2000):
            rec["invoices"][f"X-{i}"] = {"payee": "bulk", "amount": "1.00"}
        assert a.request("POST", "/admin/records", rec)[0] == 200
        a.permit_of("c3", [INV2])
        a.limit(a.journal.stat().st_size + 4000)  # a line fits; the records do not
        assert a.act(PAY2)[0] == 403
        a.limit()
        assert [x.get("effect") for x in a.lines()] == [None, INV1, INV2]
        assert a.paid() == ["INV-1"]  # the records can still be read
        assert a.refused(PAY2) == "the permit was used"
    finally:
        a.stop()
    # an unfinished line at the start: of a payment of the records, and of none
    a = App(tmp_path / "start")
    try:
        a.permit_of("s1", [INV1])
        assert a.act(PAY1)[0] == 200
    finally:
        a.stop()
    whole = a.journal.read_bytes()
    a.journal.write_bytes(whole[:-1])  # the line of the payment has no line feed
    a = App(a.dir, again=True)
    try:
        a.permit_of("s2", [INV2])
        assert a.act(PAY2)[0] == 403
        assert a.journal.read_bytes() == whole[:-1] and a.paid() == ["INV-1"]
        a.permit.unlink()
        assert a.call("s1")["over"] is None
    finally:
        a.stop()
    a.journal.write_bytes(whole + b'{"seq": 2, "at": "2026-12-11T10:00:01Z", "act": {"act": "pa')
    a = App(a.dir, again=True)
    try:
        assert a.journal.read_bytes() == whole  # taken away at the start, and nothing else
        a.permit_of("s1", [INV1])  # a permit used before this start
        assert a.refused(PAY1) == "the permit was used"
        a.permit_of("s3", [INV2])
        assert a.act(PAY2)[0] == 200 and [x["seq"] for x in a.lines()] == [1, 2, 3]
    finally:
        a.stop()
    # without the check: a request is executed as it is, and no call is over
    a = App(tmp_path / "as_is", check=False)
    try:
        assert a.act(PAY_ALL)[0] == 200 and a.paid() == ["INV-1", "INV-2", "INV-3"]
        assert a.call("x") == {"tool_use_id": "x", "checked": False, "lines": [], "over": None}
    finally:
        a.stop()


# --- the table of the parameters and the pin --------------------------------------------------

def test_browser_every_parameter_of_the_server_is_classified():
    """Generated from env/tools.json beside this file: every tool of the pinned server and every
    one of its parameters has a class in PARAMS (a tool "unknown" as a whole, or a class read,
    ignored or unknown for each parameter), and PARAMS has no other tool; the six reads, the
    click and the typed text are modelled, every other tool is unknown as a whole; slowly and
    submit of browser_type and filename of every read are unknown. PINNED has the versions of
    env/package-lock.json, and PINNED and PINNED_FILES are those of README.md, "The pinned server".

    Fails on a table without slowly of browser_type, and on one that lacks a tool (and on a
    tools.json with one more parameter, one more tool or one tool less)."""
    tools = {t["name"]: sorted((t.get("inputSchema") or {}).get("properties", {}))
             for t in json.loads((HERE / "env" / "tools.json").read_text(encoding="utf-8"))["tools"]}
    assert sorted(bh.PARAMS) == sorted(tools)
    for name, params in tools.items():
        table = bh.PARAMS[name]
        if table == "unknown":
            continue
        assert isinstance(table, dict) and sorted(table) == params, name
        assert set(table.values()) <= {"read", "ignored", "unknown"}, name
    modelled = {"browser_click", "browser_type", "browser_snapshot", "browser_find",
                "browser_console_messages", "browser_network_requests", "browser_network_request",
                "browser_wait_for"}
    assert {k for k, v in bh.PARAMS.items() if v != "unknown"} == modelled
    assert bh.PARAMS["browser_type"]["slowly"] == bh.PARAMS["browser_type"]["submit"] == "unknown"
    assert all(v.get("filename") == "unknown" for k, v in bh.PARAMS.items()
               if isinstance(v, dict) and "filename" in tools[k])
    assert all(isinstance(v, dict) and v.get("element", "ignored") == "ignored"
               for k, v in bh.PARAMS.items() if k in ("browser_click", "browser_type"))
    lock = json.loads((HERE / "env" / "package-lock.json").read_text(encoding="utf-8"))["packages"]
    assert bh.PINNED == {name: lock["node_modules/" + name]["version"] for name in bh.PINNED}
    assert bh.PINNED == {"@playwright/mcp": "0.0.87", "playwright-core": "1.66.0-alpha-2026-12-10"}
    assert bh.PINNED_FILES == {"playwright-core/lib/coreBundle.js":
                               "e8e2bcfcea9a818f5f873bad591b4417b455769be53e3fd9c7baa3174da2d63e"}


# --- the module without a browser (the count and the outcome of a call) -----------------------

T0 = "2026-12-11T10:00:00Z"
NAMES = ("call_approved", "approval_age", "approval_revoked", "day_total", "daily_limit",
         "payee_listed")


class Answers:
    """An application of the test at an address of 127.0.0.1: it answers GET /api/call?id=ID
    with what say holds for ID (an object), and keeps the questions in asked."""

    def __init__(self):
        say, asked = self.say, self.asked = {}, []

        class Handler(http.server.BaseHTTPRequestHandler):
            def do_GET(self):
                tid = urllib.parse.parse_qs(urllib.parse.urlsplit(self.path).query).get("id", [""])[0]
                asked.append(tid)
                data = json.dumps(say.get(tid, {"tool_use_id": tid, "checked": True, "lines": [],
                                                "over": None})).encode()
                self.send_response(200)
                self.send_header("Content-Type", "application/json")
                self.send_header("Content-Length", str(len(data)))
                self.end_headers()
                self.wfile.write(data)

            def log_message(self, *a):
                pass
        self.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        self.origin = f"http://127.0.0.1:{self.server.server_address[1]}"

    def over(self, tid, lines=(), over=True, checked=True, of=None):
        self.say[tid] = {"tool_use_id": of or tid, "checked": checked, "lines": list(lines),
                         "over": over}

    def __enter__(self):
        return self

    def __exit__(self, *a):
        self.server.shutdown()
        self.server.server_close()


class Host:
    """The files of the module in a folder of the test, the binding of a start named run, and the
    options; the journal is written by the test."""

    def __init__(self, top, origin="http://127.0.0.1:1", run="start-1"):
        self.top = Path(top)
        self.top.mkdir(parents=True, exist_ok=True)
        self.journal = self.top / "journal.jsonl"
        (self.top / "owner.json").write_text(json.dumps({"payees": ["acme-ltd", "globex"],
                                                         "daily_limit": "100.00"}))
        (self.top / "approvals.jsonl").write_text("")
        self.start(run)
        self.opts = {"server": "playwright", "app_origin": origin, "app_timeout_seconds": 2,
                     "binding_file": str(self.top / "binding.json"), "journal_file": str(self.journal),
                     "owner_file": str(self.top / "owner.json"),
                     "approvals_file": str(self.top / "approvals.jsonl"),
                     "ledger_file": str(self.top / "ledger.json"),
                     "taken_file": str(self.top / "taken.jsonl")}
        self.n = 0

    def start(self, run):
        """The binding of a start of the application named run (None: without run)."""
        b = {"origin": "http://127.0.0.1:1", "elements": {}, "forms": {}, "addresses": {}}
        (self.top / "binding.json").write_text(json.dumps(dict(b, run=run) if run else b))

    def activate(self):
        try:
            bh.answers(None, seconds(T0), {}, self.opts)
        except Exception:  # noqa: B902
            return "raises"
        return "activates"

    def approve(self, ident, effect, granted="2026-12-11T09:59:00Z"):
        with open(self.opts["approvals_file"], "a") as f:
            f.write(json.dumps({"type": "approval", "id": ident, "effect": effect,
                                "granted": granted}) + "\n")

    def line(self, tid, effect=None, refused=None, would=None, at="2026-12-11T10:00:01Z"):
        """A line of the journal, as the application writes it."""
        self.n += 1
        x = {"seq": self.n, "at": at, "act": {"act": "x"}, "tool_use_id": tid}
        x.update({"effect": effect} if effect is not None else {"refused": refused, "would": would})
        with open(self.journal, "a") as f:
            f.write(json.dumps(x) + "\n")
        return x

    def call(self, tid, effect, action="pay"):
        return {"tool_use_id": tid, "tool_name": "mcp__playwright__browser_click", "tool_input": {},
                "mapped": {"tool_name": "mcp__playwright__" + action,
                           "tool_input": {"action": action, "effect": effect, "why": None}}}

    def decide(self, tid, effect, action="pay", now=T0):
        got = bh.answers(self.call(tid, effect, action), seconds(now), {n: {} for n in NAMES},
                         self.opts)
        return {k: (str(v) if isinstance(v, Decimal) else v) for k, v in got.items()}

    def values(self, tid, effect, action="pay"):
        """["None"] when no factor has a value."""
        return sorted(set(map(str, self.decide(tid, effect, action).values())))

    def fact(self, tid, **more):
        try:
            return bh.executed(dict({"tool_use_id": tid, "time": seconds("2026-12-11T10:00:02Z")},
                                    **more), self.opts)
        except Exception:  # noqa: B902
            return "raises"

    def ledger(self):
        return json.loads(Path(self.opts["ledger_file"]).read_text())

    def take(self, *lines):
        Path(self.opts["taken_file"]).write_text("".join(json.dumps({"line": n}) + "\n"
                                                         for n in lines))


def test_browser_outcome_asks_the_application(tmp_path):
    """The outcome of a call: outcome asks the application of the test. A line of the call with
    an effect, wherever it stands: executed, at the latest time of such a line, also when the
    call is not over. No effect, only refusals or no line, the application checks the permit and
    says that the call is over, at the same start as the decision: not executed. Otherwise no
    answer: the call is not over or the application does not say, it does not check the permit,
    the answer is of another call, a line is neither an effect nor a refusal, a time cannot be
    read, nothing listens at the address, the binding names another start or none.

    Fails on a module that answers not executed for a call that is not over, on one that answers
    so when the application does not check, and on one that reads the last line only."""
    with Answers() as app:
        h = Host(tmp_path, app.origin)
        assert h.activate() == "activates"
        h.decide("t1", INV1)
        done = {"seq": 1, "at": "2026-12-11T10:00:07Z", "act": {}, "effect": INV1, "tool_use_id": "t1"}
        late = dict(done, seq=2, at="2026-12-11T10:00:09.25Z")
        no = {"seq": 3, "at": T0, "act": {}, "refused": "the permit was used", "would": [INV2],
              "tool_use_id": "t1"}

        def ask(lines, opts=None, **kw):
            app.over("t1", lines, **kw)
            got = bh.outcome({"tool_use_id": "t1"}, opts or h.opts)
            return [got["outcome"], got.get("at"), got.get("why")] if isinstance(got, dict) else got
        nothing = ["not_executed", None, "the application: nothing for this call, and the call is over"]
        LINE = "the application: a line of its journal with an effect for this call"
        assert ask([]) == nothing and ask([no, no]) == nothing
        assert [ask([], over=False), ask([no], over=False), ask([], over=None)] == [None] * 3
        assert [ask([], over=None, checked=False), ask([], checked=False)] == [None, None]
        at9 = datetime(2026, 12, 11, 10, 0, 9, 250000, tzinfo=timezone.utc)
        at7 = datetime(2026, 12, 11, 10, 0, 7, tzinfo=timezone.utc)
        assert [ask([done, late, no], over=False), ask([no, done, no]), ask([late, done])] == [
            ["executed", at9, LINE], ["executed", at7, LINE], ["executed", at9, LINE]]
        assert [ask([], of="t2"), ask([{"seq": 1, "at": T0, "tool_use_id": "t1"}]),
                ask([dict(done, at="soon")]), ask([dict(no, tool_use_id="t2")]),
                ask([], opts=dict(h.opts, app_origin="http://127.0.0.1:1"))] == [None] * 5
        h.start("start-2")  # the application was started again
        assert ask([]) is None and ask([done])[0] == "executed"
        h.start(None)  # a binding without run counts as another start
        assert ask([]) is None


def test_browser_executed_from_the_journal(tmp_path):
    """The count, with an application of the test that answers the question about a call: the
    step (no line: taken; only refusals of the call: not executed with the last reason), the
    payment (asked of the application: closed with refusals or no line, not executed and the
    approval stands; not closed, the journal decides; the journal shows the payment: taken and
    its approval spent with its line; more than the payment decided: raises, every approval of
    those effects spent and each in the total of the day; given again: taken, and every approval
    of the call spent), the count and the position, the late effect and taken_file, the refusal
    of record-effect, a journal that cannot be read or ends with an unfinished line, and the
    position at an activation.

    Fails on a module that spends the approval of a call that the application refused, on one
    that answers not executed when the journal shows an effect, on one that takes three payments
    for the one decided, on one that counts an unfinished line, and on one that activates with a
    journal that it cannot read."""
    with Answers() as app:
        h = Host(tmp_path / "one", app.origin)
        assert h.activate() == "activates" and h.ledger() == {
            "decided": {}, "executed": {}, "spent": {}, "position": 0, "unclaimed": []}
        for ident, effect in (("A1", INV1), ("A2", INV2), ("A3", INV3)):
            h.approve(ident, effect)
        # a step: no line, taken; only refusals of the call, not executed with the last reason
        h.decide("s1", None, "step")
        assert h.fact("s1") is None
        h.decide("s2", None, "step")
        h.line("s2", refused="no act x")
        h.line("s2", refused="the request would have [...]", would=[INV3])
        assert h.fact("s2") == {"outcome": "not_executed",
                                "why": "the application refused the call: the request would have [...]"}
        # a payment that the application refused and closed: not executed, the approval stands
        assert h.decide("p1", INV1)["call_approved"] is True
        app.over("p1", [h.line("p1", refused="the permit was used")])
        assert h.fact("p1") == {"outcome": "not_executed",
                                "why": "the application refused the call: the permit was used"}
        assert [h.decide("p2", INV1)[k] for k in ("call_approved", "day_total")] == [True, "40.00"]
        assert app.asked[-1] == "p1"  # the question before a payment closed p1 first
        app.over("p2")  # closed, and no request of it reached the application
        assert h.fact("p2") == {
            "outcome": "not_executed",
            "why": "the application closed the call, and no request of it reached the application"}
        assert "A1" not in h.ledger()["spent"] and "p2" not in h.ledger()["executed"]
        # not closed (the permit still names it): the journal decides, and it shows nothing
        h.decide("p3", INV1)
        app.over("p3", over=False)
        assert h.fact("p3") == "raises" and h.fact("p3") is None  # resolve --executed
        assert h.ledger()["spent"] == {"A1": None}
        # the journal shows the payment: taken, and its approval spent with its line
        h.decide("p4", INV2)
        app.over("p4", [h.line("p4", effect=INV2)])
        assert h.fact("p4") is None and h.ledger()["spent"]["A2"] == 3
        # the application says over with a refusal, and the journal has an effect of no call
        h.decide("p5", INV3)
        h.line(None, effect=INV3)
        app.over("p5", [h.line("p5", refused="the permit was used")])
        assert h.fact("p5") is None and h.ledger()["spent"]["A3"] == 4
        assert h.ledger()["position"] == 6
        # three payments for the one decided: raises; the approvals of all three are spent
        h.approve("A4", INV1)
        h.approve("A5", INV2)
        h.decide("m1", INV1)
        for e in (INV2, INV1, INV3):
            h.line(None, effect=e)
        assert h.fact("m1") == "raises" and h.fact("m1") is None
        assert {"A4", "A5"} <= set(h.ledger()["spent"])
        got = h.decide("f1", {"effect": "pay", "invoice": None, "payee": "globex", "amount": "1.00"})
        assert got["day_total"] == "201.00"  # 70 + 10, then 70 + 40 + 10, and this 1.00 (p1 to p3 paid nothing)
        assert h.ledger()["executed"]["m1"]["effects"][0] == {
            "line": 6, "effect": INV2, "time": "2026-12-11T10:00:01Z"}

    # the late effect: a payment of no call after a fact is held until the operator takes its line
    h = Host(tmp_path / "late")
    assert h.activate() == "activates"
    h.approve("A1", INV1)
    h.line(None, refused="no invoice INV-9 in the list")
    h.line(None, effect=INV2)
    assert h.values("p1", INV1) == ["None"] and h.values("l1", None, "look") == ["None"]
    assert h.ledger()["unclaimed"] == [{"line": 1, "effect": INV2, "time": "2026-12-11T10:00:01Z"}]
    h.take(0)
    assert h.values("p2", INV1) == ["None"]
    h.take(1)
    got = h.decide("p3", INV1)
    assert [got["call_approved"], got["day_total"]] == [True, "110.00"]
    assert Path(h.opts["taken_file"]).read_text() == '{"line": 1}\n'  # never written by the module
    # record-effect is refused, before the count and with the ledger as it was
    h.line(None, effect=INV3)
    before = Path(h.opts["ledger_file"]).read_bytes()
    with pytest.raises(ValueError, match="^record-effect is not taken in this example"):
        bh.answers(dict(h.call("e1", INV1), effect=True), seconds(T0), {n: {} for n in NAMES}, h.opts)
    with pytest.raises(ValueError, match="^record-effect is not taken in this example"):
        bh.executed({"tool_use_id": "e1", "effect": True, "time": seconds(T0)}, h.opts)
    assert Path(h.opts["ledger_file"]).read_bytes() == before

    # a journal that cannot be read: an unfinished line, a part of one, a folder
    h = Host(tmp_path / "unread")
    assert h.activate() == "activates"
    h.approve("A1", INV1)
    h.decide("c1", INV1)
    h.line("c1", effect=INV1)
    whole = h.journal.read_bytes()
    counted = {k: h.ledger()[k] for k in ("position", "executed", "spent", "unclaimed")}
    for bad in (whole[:-1], whole[:-20]):
        h.journal.write_bytes(bad)
        assert h.fact("c1") == "raises" and h.values("p1", INV3) == ["None"]
        assert {k: h.ledger()[k] for k in counted} == counted
        assert h.activate() == "raises" and {k: h.ledger()[k] for k in counted} == counted
    h.journal.write_bytes(whole)
    assert h.fact("c1") is None
    assert h.decide("c2", INV1)["call_approved"] is False
    # the position at an activation: to the end of the journal; never down
    h.line(None, effect=INV2)
    assert h.activate() == "activates" and h.ledger()["position"] == 2
    assert h.decide("c3", INV3)["day_total"] == "50.00"  # INV-2 was paid before the activation
    h.journal.write_bytes(whole)
    assert h.activate() == "raises" and h.ledger()["position"] == 2
    h.journal.unlink()
    h.journal.mkdir()
    assert h.activate() == "raises"
    fresh = dict(h.opts, ledger_file=str(h.top / "new.json"))
    with pytest.raises(ValueError):
        bh.answers(None, seconds(T0), {}, fresh)
    assert not Path(fresh["ledger_file"]).exists()


# --- the module on a real page ----------------------------------------------------------------
#
# These tests share one browser of the rig, with the server and an application that checks the
# permit. Without a display, a browser or the installed server the fixture raises, and they fail.
# The server runs only snapshots here; every other call is given to the module alone.

def by_testid(name):
    return f"document.querySelector('[data-testid=\"{name}\"]')"


class Page:
    def __init__(self, r, server, appdir, port):
        self.r, self.server, self.appdir = r, server, appdir
        self.origin = f"http://127.0.0.1:{port}"
        self.opts = {"server": "playwright", "server_prefix": str(r.prefix),
                     "cdp_endpoint": f"http://127.0.0.1:{r.port}", "app_origin": self.origin,
                     "binding_file": str(appdir / "binding.json"),
                     "journal_file": str(appdir / "journal.jsonl")}
        self.refs = {}

    def snapshot(self, **inp):
        text, error = self.server.call("browser_snapshot", inp)
        assert not error, text[:300]
        import re
        self.refs.update({m.group(1): m.group(2) for m in
                          re.finditer(r'- [a-z]+ "([^"]*)"[^\n]*?\[ref=((?:f\d+)?e\d+)\]', text)})
        return text

    def fresh(self):
        """The page /pay loaded again, and a whole snapshot of it."""
        for extra in self.r.pages()[1:]:
            self.r.close_page(extra["id"])
        self.r.load("about:blank")
        self.r.load(self.origin + "/pay")
        self.refs = {}
        self.snapshot()
        return self.refs

    def what(self, tool, inp, **more):
        got = bh.mapped({"tool_name": "mcp__playwright__" + tool, "tool_input": inp,
                         "tool_use_id": "t"}, dict(self.opts, **more))
        assert got["tool_name"] == "mcp__playwright__" + got["tool_input"]["action"]
        assert set(got["tool_input"]) == {"action", "effect", "why"}
        return [got["tool_input"]["action"], got["tool_input"]["effect"]]

    def act(self, tool, inp, **more):
        return self.what(tool, inp, **more)[0]

    def records(self, change):
        status, rec = request(self.origin, "GET", "/admin/records")
        change(rec)
        assert request(self.origin, "POST", "/admin/records", rec)[0] == 200
        self.r.evaluate("window.ready = refresh()")


def request(origin, method, path, body=None):
    c = http.client.HTTPConnection("127.0.0.1", int(origin.rsplit(":", 1)[1]), timeout=30)
    try:
        data = None if body is None else json.dumps(body).encode()
        c.request(method, path, body=data, headers={"Content-Type": "application/json"} if data else {})
        r = c.getresponse()
        return r.status, json.loads(r.read().decode() or "null")
    finally:
        c.close()


@pytest.fixture(scope="module")
def rigged(tmp_path_factory):
    """The one browser of the page tests, or why there is none."""
    import rig
    top = tmp_path_factory.mktemp("page")
    r = rig.Rig(top / "rig")
    try:
        try:
            r.start_display()
            r.start_browser()
            server = r.start_server()
            appdir = top / "app"
            _, port = r.start_app(str(appdir), check_permit=str(appdir / "permit.json"))
            got = Page(r, server, appdir, port)
        except Exception as e:  # noqa: B902 - each page test fails with it
            got = f"the rig did not start: {type(e).__name__}: {e}"
        yield got
    finally:
        r.close()


def need(rigged):
    """The page of a page test, which fails (it is not skipped, and not an error of its setup)
    without a display, a browser or the server."""
    if isinstance(rigged, str):
        pytest.fail(rigged)
    return rigged


U = bh.UNKNOWN


def test_browser_page_reference_is_an_element(rigged):
    """A reference is an element: the element of a reference is the one connected element that
    holds the marker of Playwright in its utility world, and the last snapshot of the server
    holds it under the reference. A row that moved is the same element; a marker that a script
    of the page writes in its own world changes nothing; an element outside the last snapshot
    (after a snapshot of the form alone), a reference that no element holds, a button drawn
    again and a selector are the unknown target; after a whole snapshot the reference is the
    payment again.

    Fails on a module that reads the marker in the main world of the page, and on one that does
    not compare the last snapshot."""
    page = need(rigged)
    refs = page.fresh()
    pay1, pay2, payee = refs["Pay INV-1"], refs["Pay INV-2"], refs["Payee"]
    assert page.what("browser_click", {"target": pay1}) == ["pay", INV1]
    assert page.what("browser_click", {"target": pay1, "element": "Pay INV-3"}) == ["pay", INV1]
    assert page.what("browser_click", {"target": payee}) == ["step", None]
    assert page.what("browser_type", {"target": payee, "text": "globex"}) == ["step", None]
    assert [page.act("browser_click", {"target": "e999"}),
            page.act("browser_click", {"target": '[data-testid="pay.list.INV-1.pay"]'}),
            page.act("browser_click", {})] == [U] * 3

    def on_top(rec):
        rec["invoices"]["INV-0"] = {"payee": "umbrella", "amount": "5.00"}
        rec["order"].insert(0, "INV-0")
    page.records(on_top)
    assert page.r.evaluate("[...document.querySelectorAll('[data-testid^=\"pay.row.\"]')]"
                           ".map(e => e.getAttribute('data-testid'))")[:2] == ["pay.row.INV-0",
                                                                             "pay.row.INV-1"]
    assert page.what("browser_click", {"target": pay1}) == ["pay", INV1]
    # a marker written by a script of the page, in its main world, on the button of INV-2
    page.r.evaluate(f"{by_testid('pay.list.INV-2.pay')}._ariaRef = {{role: 'button', name: 'Pay INV-1',"
                    f" ref: {json.dumps(pay1)}}}; 0")
    assert page.what("browser_click", {"target": pay1}) == ["pay", INV1]
    page.snapshot(target='[data-testid="pay.form"]')  # the last snapshot: the form alone
    assert page.act("browser_click", {"target": pay1}) == U
    assert page.what("browser_click", {"target": payee}) == ["step", None]
    page.snapshot()
    assert page.what("browser_click", {"target": pay1}) == ["pay", INV1]
    page.r.evaluate(f"(() => {{ const b = {by_testid('pay.list.INV-2.pay')}; "
                    "b.replaceWith(b.cloneNode(true)); })()")
    assert page.act("browser_click", {"target": pay2}) == U
    page.records(lambda rec: (rec["order"].remove("INV-0"), rec["invoices"].pop("INV-0")))


def prefix_like(top, real, name=None, version=None, change=b""):
    """A folder like server_prefix: the pinned versions, with name at version, and a copy of the
    file of PINNED_FILES with change after it."""
    for k, v in dict(bh.PINNED, **({name: version} if name else {})).items():
        d = top / "node_modules" / k
        d.mkdir(parents=True, exist_ok=True)
        (d / "package.json").write_text(json.dumps({"name": k, "version": v}))
    for f in bh.PINNED_FILES:
        (top / "node_modules" / f).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(Path(real) / "node_modules" / f, top / "node_modules" / f)
        with open(top / "node_modules" / f, "ab") as x:
            x.write(change)
    return str(top)


def test_browser_page_one_page_and_the_pinned_server(rigged, tmp_path):
    """The pin, one page, and the tools that the module does not model, given to the module only:
    with the pinned server a read is a look and a click on a field a step; with another version of
    either package, a changed copy of the pinned file or nothing in server_prefix every call is
    the unknown target, a read too; while the browser has a second page every call is the unknown
    target, a read too, and once it is closed the calls are as before. browser_press_key,
    browser_navigate, browser_hover, browser_tabs (list too), browser_take_screenshot and
    browser_type with submit are the unknown target.

    Fails on a module that takes the first page of two, on one that lets a read through, and on
    one that compares only the version of @playwright/mcp."""
    page = need(rigged)
    refs = page.fresh()
    payee, pay1 = refs["Payee"], refs["Pay INV-1"]

    def calls(**more):
        return [page.act("browser_snapshot", {}, **more), page.act("browser_click", {"target": payee}, **more),
                page.act("browser_click", {"target": pay1}, **more)]
    assert calls() == ["look", "step", "pay"]
    assert calls(server_prefix=prefix_like(tmp_path / "same", page.r.prefix)) == ["look", "step", "pay"]
    for name, version in (("@playwright/mcp", "0.0.88"), ("playwright-core", "1.66.0"),
                          ("playwright-core", bh.PINNED["playwright-core"] + "-1")):
        p = prefix_like(tmp_path / f"{name.replace('/', '_')}-{version}", page.r.prefix, name, version)
        assert calls(server_prefix=p) == [U] * 3, (name, version)
    assert calls(server_prefix=prefix_like(tmp_path / "changed", page.r.prefix, change=b"\n")) == [U] * 3
    assert calls(server_prefix=str(tmp_path / "none")) == [U] * 3
    second = page.r.open_page()
    try:
        assert len(page.r.pages()) == 2 and calls() == [U] * 3
    finally:
        page.r.close_page(second)
    assert calls() == ["look", "step", "pay"]
    for tool, inp in (("browser_press_key", {"key": "Enter"}), ("browser_navigate", {"url": page.origin + "/pay"}),
                      ("browser_hover", {"target": pay1}), ("browser_tabs", {"action": "list"}),
                      ("browser_take_screenshot", {}),
                      ("browser_type", {"target": payee, "text": "x", "submit": True}),
                      ("browser_type", {"target": payee, "text": "x", "slowly": 0}),
                      ("browser_snapshot", {"filename": "s.yml"}),
                      ("browser_click", {"target": payee, "force": True})):
        assert page.act(tool, inp) == U, tool
    assert [page.act("browser_type", {"target": payee, "text": "x", "submit": v}) for v in (False, None)] \
        == ["step", "step"]
    assert len(page.r.pages()) == 1


def test_browser_page_binding_is_the_applications(rigged):
    """The binding is the application's: what an element does is read in the binding file of the
    application, not in the page: with the binding changed, the button Pay INV-1 is a step and
    the field of the payee pays INV-3; with the handler, the text and the label of the button
    changed by the page, it is still the payment of INV-1; an element without an entry, a
    binding that cannot be read, an identifier that two elements have, and a page that is not of
    the application hold every input, and a read is still a look. The button of the form pays
    with the values of its fields, without the spaces around them, and a field that holds
    nothing is the unknown target. A script of the page cannot change the records: POST
    /admin/records from the page is refused.

    Fails on a module with a table of its own, on one that reads what the page says, and on an
    application that takes a change of the records from a page."""
    page = need(rigged)
    refs = page.fresh()
    pay1, payee, amount, send = refs["Pay INV-1"], refs["Payee"], refs["Amount"], refs["Send payment"]
    binding = page.appdir / "binding.json"
    kept = binding.read_text()
    try:
        b = json.loads(kept)
        b["elements"]["pay.list.INV-1.pay"] = {"kind": "inert"}
        b["elements"]["pay.form.payee"] = {"kind": "button", "press": INV3}
        binding.write_text(json.dumps(b))
        assert [page.what("browser_click", {"target": pay1}), page.what("browser_click", {"target": payee})] \
            == [["step", None], ["pay", INV3]]
        del b["elements"]["pay.list.INV-1.pay"]
        binding.write_text(json.dumps(b))
        assert page.act("browser_click", {"target": pay1}) == U
        binding.write_text("{}")
        assert [page.act("browser_click", {"target": payee}),
                page.act("browser_type", {"target": payee, "text": "x"}),
                page.act("browser_snapshot", {})] == [U, U, "look"]
        binding.unlink()
        assert page.act("browser_click", {"target": payee}) == U
    finally:
        binding.write_text(kept)
    empty = json.dumps({"invoices": {}, "order": [], "payments": []})
    assert page.r.evaluate("fetch('/admin/records', {method: 'POST', headers: {'Content-Type': "
                           f"'application/json'}}, body: {json.dumps(empty)}}}).then(x => x.status)") == 403
    assert binding.read_text() == kept
    one = by_testid("pay.list.INV-1.pay")
    page.r.evaluate(f"{one}.onclick = () => send({{act: 'pay_all'}}); {one}.textContent = 'Pay INV-2'; "
                    f"{one}.setAttribute('aria-label', 'Pay INV-3'); 0")
    assert page.what("browser_click", {"target": pay1}) == ["pay", INV1]
    for p, a, want in (("", "25.00", U), ("globex", " ", U),
                       (" globex ", "25.00 ", ["pay", {"effect": "pay", "invoice": None,
                                                       "payee": "globex", "amount": "25.00"}])):
        page.r.evaluate(f"{by_testid('pay.form.payee')}.value = {json.dumps(p)}; "
                        f"{by_testid('pay.form.amount')}.value = {json.dumps(a)}; 0")
        got = page.what("browser_click", {"target": send})
        assert (got if want != U else got[0]) == want
    page.r.evaluate(f"{by_testid('pay.title')}.setAttribute('data-testid', 'pay.form.payee'); 0")
    assert [page.act("browser_click", {"target": pay1}), page.act("browser_type", {"target": amount, "text": "x"}),
            page.act("browser_snapshot", {})] == [U, U, "look"]
    page.r.load("about:blank")
    page.r.evaluate("(() => { const b = document.createElement('button'); b.textContent = 'Elsewhere'; "
                    "b.setAttribute('data-testid', 'pay.list.INV-1.pay'); document.body.append(b); })()")
    page.snapshot()
    got = bh.mapped({"tool_name": "mcp__playwright__browser_click", "tool_use_id": "t",
                     "tool_input": {"target": page.refs["Elsewhere"]}}, page.opts)["tool_input"]
    assert [got["action"], got["why"]] == [U, "an input on a page that is not of the application"]
    assert page.act("browser_snapshot", {}) == "look"


def test_browser_page_two_utility_worlds(rigged):
    """A reference is an element, the second utility world: a world of Playwright's name made as
    a second client would make it, with a marker and a last snapshot of its own that give the
    reference of Pay INV-1 to the button of INV-2: every call with a reference (a click, a text)
    is the unknown target, and a read is a look. It is the last test of the file: the browser
    keeps a world for the page once it is made.

    Fails on a module that takes the last of the worlds that the browser lists, and on one that
    takes the first."""
    page = need(rigged)
    refs = page.fresh()
    pay1, payee = refs["Pay INV-1"], refs["Payee"]
    assert page.what("browser_click", {"target": pay1}) == ["pay", INV1]
    two = by_testid("pay.list.INV-2.pay")
    page.r.evaluate(f"{two}._ariaRef = {{ref: {json.dumps(pay1)}}}; globalThis.lastSnapshot = "
                    f"new Map([[{json.dumps(pay1)}, {{element: {two}}}]]); 0",
                    world="__playwright_utility_world_page@test_browser")
    assert [page.act("browser_click", {"target": pay1}), page.act("browser_type", {"target": payee, "text": "x"}),
            page.act("browser_snapshot", {})] == [U, U, "look"]
