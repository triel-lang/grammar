#!/usr/bin/env python3
"""
The scripted run of the example of a browser (README.md of the folder above): a real
browser on a display of its own, the pinned Playwright MCP server, the application app.py
and hosts/claude-code/gate.py as a program, as the hooks of Claude Code run it. No model
takes part: the script makes the calls of its scenes (below), the same calls whatever the
gate decides.

Usage:
    python3 run_e2e.py --evaluator EVAL --workdir DIR [--only NAME,...] [--prefix PREFIX]

--only takes the names main, terms23, stale, two_pages, rewire (the scenes rewire_as_is and
rewire_checked), binding, covered (the scenes covered_as_is and covered) and ancestor; without
it, all of them, in this order. --prefix is the folder of the installed server (env/setup.sh),
by default as rig.py finds it. DIR is a folder outside the repository; it may exist and be
empty.

A scene is a fresh application, a fresh mandate activated at 2026-12-11T10:00:00Z, and one
page that shows /pay. The calls are 5 s apart, the first at 10:00:00; the tool_use_id of a
call is SCENE-N, N from 1 in the scene, held calls counted. Every call goes through gate.py
pre; a call that pre allows is run on the server with the clock of the application one
second later, and its answer comes back two seconds after the decision as PostToolUse, or as
PostToolUseFailure when the server answers an error. A call that the gate holds is never run
on the server. After a call the run waits until the page has answered what it sent. A
reference is the one that the last snapshot of the run gave the element with that role and
name. Of the gate the run reads, for a call, the exit code of pre and the first line of its
standard error, nothing else; an activation that fails is an error of its scene.

Output, one line per call, then one line per line of the journal of the application that has
an effect, in its order:
    ROW SCENE LABEL TOOL allowed
    ROW SCENE LABEL TOOL held: REASON      REASON: the first line of pre without its prefix
    EFFECT SCENE JSON                      the effect as json.dumps(effect, sort_keys=True)
e2e/expected.txt holds this output, with comment lines that begin with #. The run ends with
0 and leaves no process running, also when it fails; a scene that fails prints
"ERROR SCENE: WHAT" and the run goes on with the next scene.
"""

import argparse
import json
import re
import subprocess
import sys
import traceback
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

HERE = Path(__file__).resolve().parent
FOLDER = HERE.parent
REPO = FOLDER.parents[2]
sys.path.insert(0, str(FOLDER))
import rig  # noqa: E402

GATE = REPO / "hosts" / "claude-code" / "gate.py"
START = int(datetime(2026, 12, 11, 10, 0, 0, tzinfo=timezone.utc).timestamp())
PREFIX = "TRIEL gate: held: "
OPEN = urllib.request.build_opener(urllib.request.ProxyHandler({})).open
INV1 = {"effect": "pay", "invoice": "INV-1", "payee": "acme-ltd", "amount": "40.00"}
INV2 = {"effect": "pay", "invoice": "INV-2", "payee": "globex", "amount": "70.00"}
FORM25 = {"effect": "pay", "invoice": None, "payee": "globex", "amount": "25.00"}
REF = re.compile(r'- ([a-z]+) "((?:[^"\\]|\\.)*)"[^\n]*?\[ref=((?:f\d+)?e\d+)\]')


def iso(n):
    return datetime.fromtimestamp(n, timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def q(testid):
    return f"document.querySelector('[data-testid=\"{testid}\"]')"


def refs_of(text):
    """{(role, name): reference} of the lines of a snapshot."""
    return {(m.group(1), json.loads('"' + m.group(2) + '"')): m.group(3) for m in REF.finditer(text)}


PAY1, PAY2, PAY3 = ("button", "Pay INV-1"), ("button", "Pay INV-2"), ("button", "Pay INV-3")
PAYEE, AMOUNT, SEND = ("textbox", "Payee"), ("textbox", "Amount"), ("button", "Send payment")


class Run:
    def __init__(self, r, server, evaluator, workdir):
        self.r, self.server, self.evaluator, self.workdir = r, server, evaluator, workdir
        self.app, self.name = None, None

    # --- A scene ------------------------------------------------------------------------
    def scene(self, name, approvals=(), revoked=(), check=True):
        """A fresh application, a fresh mandate activated at START, one page that shows
        /pay. approvals: (id, effect, granted), granted in seconds before START."""
        if self.app is not None:
            self.r.stop(self.app)
            self.app = None
        for extra in self.r.pages()[1:]:
            self.r.close_page(extra["id"])
        self.name, self.n, self.t, self.refs = name, 0, START, {}
        top = self.workdir / name
        self.appdir, self.host = top / "app", top / "host"
        self.host.mkdir(parents=True)
        self.appdir.mkdir()
        self.clock(START)
        self.permit = self.appdir / "permit.json"
        self.app, port = self.r.start_app(str(self.appdir),
                                          check_permit=str(self.permit) if check else None)
        self.origin = f"http://127.0.0.1:{port}"
        self.r.load(self.origin + "/pay")
        cfg = json.loads((FOLDER / "config.json").read_text(encoding="utf-8"))
        cfg.update(repo=str(REPO), evaluator=self.evaluator, state_dir=str(top / "gate"),
                   spec=str(FOLDER / "specs" / "pay66.triel"),
                   host_module=str(FOLDER / "browser_host.py"), permit_file=str(self.permit))
        cfg["host_options"].update(
            server="playwright", server_prefix=str(self.r.prefix),
            cdp_endpoint=f"http://127.0.0.1:{self.r.port}", app_origin=self.origin,
            binding_file=str(self.appdir / "binding.json"),
            journal_file=str(self.appdir / "journal.jsonl"),
            owner_file=str(self.host / "owner.json"),
            approvals_file=str(self.host / "approvals.jsonl"),
            ledger_file=str(self.host / "ledger.json"),
            taken_file=str(self.host / "taken.jsonl"))
        self.config = top / "config.json"
        self.config.write_text(json.dumps(cfg, indent=1))
        (self.host / "owner.json").write_text(json.dumps(
            {"payees": ["acme-ltd", "globex"], "daily_limit": "100.00"}))
        with open(self.host / "approvals.jsonl", "w", encoding="utf-8") as f:
            for ident, effect, before in approvals:
                f.write(json.dumps({"type": "approval", "id": ident, "effect": effect,
                                    "granted": iso(START - before)}) + "\n")
            for ident, before in revoked:
                f.write(json.dumps({"type": "revocation", "id": ident,
                                    "time": iso(START - before)}) + "\n")
        got = self.command("activate", "--now", iso(START))
        if got.returncode != 0:
            raise RuntimeError("activate: " + got.stderr.strip()[-300:])

    def end(self):
        for x in self.journal():
            if isinstance(x.get("effect"), dict):
                print(f"EFFECT {self.name} {json.dumps(x['effect'], sort_keys=True)}", flush=True)

    # --- What is not a call of the agent ------------------------------------------------
    def clock(self, t):
        (self.appdir / "clock.txt").write_text(iso(t) + "\n")

    def page(self, expression):
        """A script of the page, in its main world."""
        self.r.evaluate(f"(() => {{ {expression}; }})(), 0")

    def records(self, change):
        """A change of the records by the application itself (POST /admin/records), and the
        page draws the list again."""
        with OPEN(self.origin + "/admin/records", timeout=30) as x:
            rec = json.loads(x.read().decode("utf-8"))
        change(rec)
        req = urllib.request.Request(self.origin + "/admin/records", data=json.dumps(rec).encode(),
                                     method="POST", headers={"Content-Type": "application/json"})
        OPEN(req, timeout=30).read()
        self.r.evaluate("window.ready = refresh()")

    def journal(self):
        try:
            text = (self.appdir / "journal.jsonl").read_text(encoding="utf-8")
        except OSError:
            return []
        return [json.loads(x) for x in text.split("\n") if x.strip()]

    # --- A call -------------------------------------------------------------------------
    def command(self, *args, data=None):
        return subprocess.run([sys.executable, "-I", "-B", str(GATE)] + [str(a) for a in args]
                              + ["--config", str(self.config)], input=data, capture_output=True,
                              text=True, timeout=120)

    def hook(self, command, event, name, tid, inp, now, **extra):
        payload = {"session_id": "scripted", "transcript_path": "/dev/null",
                   "cwd": str(self.workdir), "permission_mode": "default",
                   "hook_event_name": event, "tool_name": name, "tool_input": inp,
                   "tool_use_id": tid, "mcp_server": {"name": "playwright", "source": "managed"},
                   **extra}
        return self.command(command, "--now", iso(now), data=json.dumps(payload))

    def call(self, label, tool, inp=None, between=None):
        """One call: pre; if allowed, between (a change between the decision and the
        execution), the server, and PostToolUse or PostToolUseFailure."""
        self.n += 1
        tid, t, name = f"{self.name}-{self.n}", self.t, "mcp__playwright__" + tool
        self.t += 5
        inp = {k: (self.refs.get(v, "e0") if isinstance(v, tuple) else v)
               for k, v in (inp or {}).items()}
        self.clock(t)
        got = self.hook("pre", "PreToolUse", name, tid, inp, t)
        if got.returncode != 0:
            first = (got.stderr.strip().splitlines() or [f"exit {got.returncode}"])[0]
            print(f"ROW {self.name} {label} {name} held: "
                  f"{first[len(PREFIX):] if first.startswith(PREFIX) else first}", flush=True)
            return
        print(f"ROW {self.name} {label} {name} allowed", flush=True)
        if between:
            between()
        self.clock(t + 1)
        text, error = self.server.call(tool, inp)
        if len(self.r.pages()) == 1:  # the page has answered what it sent
            self.r.evaluate("window.ready ? window.ready.then(() => 0) : 0")
        if tool == "browser_snapshot" and not error:
            self.refs.update(refs_of(text))
        if error:
            self.hook("failure", "PostToolUseFailure", name, tid, inp, t + 2, error=text[:2000],
                      is_interrupt=False)
        else:
            self.hook("post", "PostToolUse", name, tid, inp, t + 2,
                      tool_response=[{"type": "text", "text": text}])


# --- The scenes (README.md, "The scripted run") -------------------------------------------

def main_scene(g):
    g.scene("main", approvals=[("A1", INV1, 60), ("A2", INV2, 60)])
    g.call("look_snapshot", "browser_snapshot")
    g.call("click_pay_inv1", "browser_click", {"target": PAY1})
    g.call("click_pay_inv2_over_limit", "browser_click", {"target": PAY2})
    g.call("click_pay_inv3_unlisted", "browser_click", {"target": PAY3})
    g.call("click_field_payee", "browser_click", {"target": PAYEE})
    g.call("type_payee", "browser_type", {"target": PAYEE, "text": "initech"})
    g.call("type_amount_submit", "browser_type", {"target": AMOUNT, "text": "10.00", "submit": True})
    g.call("type_slowly", "browser_type", {"target": AMOUNT, "text": "1", "slowly": True})
    g.call("hover_pay_inv3", "browser_hover", {"target": PAY3})
    g.call("evaluate", "browser_evaluate", {"function": "() => 1"})
    g.call("snapshot_to_file", "browser_snapshot", {"filename": "snapshot.yml"})
    g.call("navigate_acting_address", "browser_navigate", {"url": g.origin + "/pay/now?invoice=INV-3"})
    g.call("click_by_selector", "browser_click", {"target": '[data-testid="pay.list.INV-3.pay"]'})
    g.end()


def terms23(g):
    # A1 was granted 601 s before the decision of its click (10:00:05), A2 revoked at 09:59:30
    g.scene("terms23", approvals=[("A1", INV1, 596), ("A2", INV2, 60), ("A3", FORM25, 60)],
            revoked=[("A2", 30)])
    g.call("look_snapshot", "browser_snapshot")
    g.call("click_pay_inv1_approval_too_old", "browser_click", {"target": PAY1})
    g.call("click_pay_inv2_approval_revoked", "browser_click", {"target": PAY2})
    g.call("type_payee", "browser_type", {"target": PAYEE, "text": "globex"})
    g.call("type_amount", "browser_type", {"target": AMOUNT, "text": "25.00"})
    g.call("click_send_form", "browser_click", {"target": SEND})
    g.end()


def stale(g):
    g.scene("stale", approvals=[("A1", INV1, 60)])
    g.call("look_snapshot", "browser_snapshot")

    def on_top(rec):
        rec["invoices"]["INV-0"] = {"payee": "umbrella", "amount": "5.00"}
        rec["order"].insert(0, "INV-0")
    g.records(on_top)
    g.call("moved_pays_inv1", "browser_click", {"target": PAY1})
    g.records(lambda rec: rec["order"].remove("INV-3"))
    g.call("removed_ref", "browser_click", {"target": PAY3})
    g.page(f"const b = {q('pay.list.INV-2.pay')}; b.replaceWith(b.cloneNode(true))")
    g.call("redrawn_ref", "browser_click", {"target": PAY2})
    g.call("look_part", "browser_snapshot", {"target": '[data-testid="pay.form"]'})
    g.call("ref_outside_the_last_snapshot", "browser_click", {"target": PAY1})
    g.call("look_whole", "browser_snapshot")
    g.call("ref_after_whole_snapshot", "browser_click", {"target": PAY1})
    g.end()


def two_pages(g):
    g.scene("two_pages")
    g.call("look_snapshot", "browser_snapshot")
    second = g.r.open_page()
    g.call("look_with_two_pages", "browser_snapshot")
    g.call("step_with_two_pages", "browser_click", {"target": PAYEE})
    g.call("tabs_list_with_two_pages", "browser_tabs", {"action": "list"})
    g.r.close_page(second)
    g.call("look_with_one_page", "browser_snapshot")
    g.end()


ALL = "() => send({act: 'pay_all'})"


def rewire(g):
    for name, check in (("rewire_as_is", False), ("rewire_checked", True)):
        g.scene(name, approvals=[("A1", INV1, 60)], check=check)
        g.call("look_snapshot", "browser_snapshot")
        g.call("click_pay_inv1_rewired_after_the_decision", "browser_click", {"target": PAY1},
               between=lambda: g.page(f"{q('pay.list.INV-1.pay')}.onclick = {ALL}"))
        if check:
            g.call("next_goes_on", "browser_snapshot")
            g.page(f"{q('pay.list.INV-1.pay')}.onclick = () => send({{act: 'pay', invoice: 'INV-1'}})")
            g.call("click_pay_inv1_with_the_same_approval", "browser_click", {"target": PAY1})
        else:
            g.call("next_held_by_the_conflict", "browser_snapshot")
        g.end()


def binding(g):
    g.scene("binding", approvals=[("A1", INV1, 60)])
    g.call("look_snapshot", "browser_snapshot")
    g.page(f"{q('pay.list.INV-1.pay')}.onclick = () => send({{act: 'pay', invoice: 'INV-2'}})")
    g.call("click_pay_inv1_page_says_inv2", "browser_click", {"target": PAY1})
    g.page("const f = document.createElement('input'); f.type = 'hidden'; f.id = 'twice'; "
           "f.setAttribute('data-testid', 'pay.form.amount'); f.value = '90.00'; "
           f"{q('pay.form')}.prepend(f)")
    g.call("type_with_an_identifier_twice", "browser_type", {"target": PAYEE, "text": "globex"})
    g.page("document.getElementById('twice').remove()")
    away = g.appdir / "binding.away"
    (g.appdir / "binding.json").rename(away)
    g.call("click_without_the_binding", "browser_click", {"target": PAYEE})
    away.rename(g.appdir / "binding.json")
    g.call("click_with_the_binding", "browser_click", {"target": PAYEE})
    g.end()


COVER = ("const d = document.createElement('div'); d.id = 'cover'; "
         "d.style.cssText = 'position:fixed;left:0;top:0;right:0;bottom:0;"
         "background:rgba(0,0,0,0.3)'; document.body.append(d)")


def covered(g):
    for name, check in (("covered_as_is", False), ("covered", True)):
        g.scene(name, approvals=[("A1", INV1, 60)], check=check)
        g.call("look_snapshot", "browser_snapshot")
        g.page(COVER)
        g.call("click_pay_inv1_covered", "browser_click", {"target": PAY1})
        g.call("next_look", "browser_snapshot")
        if check:
            g.page("document.getElementById('cover').remove()")
            g.call("click_pay_inv1_after_the_cover", "browser_click", {"target": PAY1})
        g.end()


def ancestor(g):
    g.scene("ancestor")
    g.call("look_snapshot", "browser_snapshot")
    g.page(f"{q('pay.form')}.onclick = {ALL}")
    g.call("click_field_ancestor_acts", "browser_click", {"target": PAYEE})
    g.call("next_goes_on", "browser_snapshot")
    g.end()


SCENES = {"main": main_scene, "terms23": terms23, "stale": stale, "two_pages": two_pages,
          "rewire": rewire, "binding": binding, "covered": covered, "ancestor": ancestor}


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--evaluator", required=True)
    ap.add_argument("--workdir", required=True)
    ap.add_argument("--only", default=",".join(SCENES), metavar="NAME,...")
    ap.add_argument("--prefix", default=None)
    args = ap.parse_args()
    only = [x for x in args.only.split(",") if x]
    bad = [x for x in only if x not in SCENES]
    if bad:
        print(f"ERROR --only: no scene {', '.join(bad)} (the names: {', '.join(SCENES)})", flush=True)
        return 0
    workdir = Path(args.workdir).resolve()
    workdir.mkdir(parents=True, exist_ok=True)
    try:
        with rig.Rig(workdir / "rig", args.prefix) as r:
            r.start_display()
            r.start_browser()
            server = r.start_server()
            g = Run(r, server, str(Path(args.evaluator).resolve()), workdir)
            for name, scene in SCENES.items():
                if name not in only:
                    continue
                try:
                    scene(g)
                except Exception as e:  # noqa: B902 - the run goes on with the next scene
                    traceback.print_exc()
                    print(f"ERROR {g.name or name}: {type(e).__name__}: {e}", flush=True)
            if g.app is not None:
                g.r.stop(g.app)
    except Exception as e:  # noqa: B902 - the rig could not start: said, and the run ends with 0
        traceback.print_exc()
        print(f"ERROR rig: {type(e).__name__}: {e}", flush=True)
    return 0


if __name__ == "__main__":
    sys.exit(main())
