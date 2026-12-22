#!/usr/bin/env python3
"""app.py - a made-up page of payments for the example of a browser: standard library only,
no money, no bank. It checks the permit of the gate before every request of an effect
(with --check-permit), keeps a journal of every request of an effect, and tells the host
module, in binding.json, what each element of its page and each of its addresses does.

    python3 app.py --dir DIR --port PORT [--check-permit PERMIT_FILE]

With port 0 it takes a free port of 127.0.0.1. The first line of its standard output is
"PORT N"; it writes nothing more there (its log goes to standard error).

Files in DIR:
- records.json: {"invoices": {ID: {"payee", "amount"}}, "order": [ID], "payments":
  [{"invoice", "payee", "amount", "time"}]}, written whole (a new file, then a rename);
- binding.json: {"origin", "run", "elements", "forms", "addresses"}, written whole at the
  start and whenever the invoices or their list change;
- clock.txt: the clock of the application (ISO-8601 UTC), written by whoever runs it;
  without it a request of an effect is refused;
- journal.jsonl: one JSON line per effect made and one per refused request.

The journal (README.md, "The journal of the application"): the lines of a request are
written in one step and saved before the first payment of the request; when they cannot be written the
journal is taken back to the length that it had before, and when it cannot be taken
back the application makes no payment, writes nothing more and does not say that a call
is over, until it is started again. It pays only with the journal that it wrote: it
keeps the length of the file, and while the file is not there or has another length it
writes nothing and pays nothing. At its start every payment of the records must have a
line of its own in the journal; then an unfinished line at the end is taken away.
"""
import argparse
import http.server
import json
import os
import re
import secrets
import stat
import sys
import threading
import urllib.parse
from collections import Counter
from datetime import datetime
from pathlib import Path

FIRST = {"invoices": {"INV-1": {"payee": "acme-ltd", "amount": "40.00"},
                      "INV-2": {"payee": "globex", "amount": "70.00"},
                      "INV-3": {"payee": "initech", "amount": "10.00"}},
         "order": ["INV-1", "INV-2", "INV-3"], "payments": []}
FORM = {"effect": "pay", "invoice": None,
        "fields": {"payee": "pay.form.payee", "amount": "pay.form.amount"}}
CLOCK = re.compile(r"\d{4}-\d{2}-\d{2}T\d{2}:\d{2}:\d{2}(\.\d+)?Z\Z")
MOST = 1 << 20  # the largest body of a request


class Refused(Exception):
    pass


def write_whole(path, data):
    """The file at path holds data, whole: a new file in the same folder, saved, then one
    rename. When a write fails the file at path is as it was."""
    tmp = path.with_name(f".{path.name}.{os.getpid()}.{threading.get_ident()}.tmp")
    fd = os.open(tmp, os.O_WRONLY | os.O_CREAT | os.O_TRUNC | os.O_CLOEXEC, 0o644)
    try:
        view = memoryview(data)
        while view:
            n = os.write(fd, view)
            view = view[n:]
        os.fsync(fd)
        os.close(fd)
        fd = None
        os.replace(tmp, path)
    except BaseException:
        if fd is not None:
            os.close(fd)
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def records_ok(rec):
    """Whether rec has the form of the records."""
    if not isinstance(rec, dict) or set(rec) != {"invoices", "order", "payments"}:
        return False
    inv, order, pays = rec["invoices"], rec["order"], rec["payments"]
    if not isinstance(inv, dict) or not isinstance(order, list) or not isinstance(pays, list):
        return False
    for k, v in inv.items():
        if not (isinstance(v, dict) and isinstance(v.get("payee"), str)
                and isinstance(v.get("amount"), str)):
            return False
    if len(set(map(str, order))) != len(order) or any(
            not isinstance(i, str) or i not in inv for i in order):
        return False
    return all(isinstance(p, dict) and all(isinstance(p.get(k), (str, type(None)))
                                           for k in ("invoice", "payee", "amount", "time"))
               for p in pays)


def effect_of(rec, invoice):
    v = rec["invoices"][invoice]
    return {"effect": "pay", "invoice": invoice, "payee": v["payee"], "amount": v["amount"]}


def effects_of(rec, act):
    """The effects that the request act would have on the records rec now; Refused with the
    reason of a request that has no effect."""
    name = act.get("act") if isinstance(act, dict) else None
    if name == "pay":
        invoice = act.get("invoice")
        if not isinstance(invoice, str) or invoice not in rec["order"]:
            raise Refused(f"no invoice {invoice if isinstance(invoice, str) else json.dumps(invoice)}"
                          " in the list")
        return [effect_of(rec, invoice)]
    if name == "pay_form":
        payee, amount = act.get("payee"), act.get("amount")
        if not isinstance(payee, str) or not isinstance(amount, str) \
                or not payee.strip() or not amount.strip():
            raise Refused("the form has no payee or no amount")
        return [{"effect": "pay", "invoice": None, "payee": payee.strip(), "amount": amount.strip()}]
    if name == "pay_all":
        if not rec["order"]:
            raise Refused("no invoice in the list")
        return [effect_of(rec, i) for i in rec["order"]]
    raise Refused(f"no act {name if isinstance(name, str) else json.dumps(name)}")


def address(invoice):
    return "/pay/now?invoice=" + urllib.parse.quote(invoice, safe="-._~")


class App:
    def __init__(self, folder, port, permit):
        self.dir = Path(folder)
        self.dir.mkdir(parents=True, exist_ok=True)
        self.records_file = self.dir / "records.json"
        self.binding_file = self.dir / "binding.json"
        self.journal = self.dir / "journal.jsonl"
        self.clock_file = self.dir / "clock.txt"
        self.permit = Path(permit) if permit else None
        self.run = "run-" + secrets.token_hex(8)  # new at every start, never read from the disk
        self.lock = threading.Lock()  # every request, and the answer about a call
        self.over = set()             # the calls that the application closed for good
        self.broken = None            # why the application pays nothing until a new start
        self.port = port
        if self.records_file.exists():
            self.records = json.loads(self.records_file.read_text(encoding="utf-8"))
            if not records_ok(self.records):
                raise SystemExit(f"app.py: {self.records_file} is not records")
        else:
            self.records = json.loads(json.dumps(FIRST))
            write_whole(self.records_file, self.encode(self.records))
        self.start_journal()

    @staticmethod
    def encode(x):
        return (json.dumps(x, indent=1) + "\n").encode("utf-8")

    # --- the journal --------------------------------------------------------------------
    def read_journal(self):
        """(the finished lines as objects, the bytes of the file, the length of its finished
        lines); OSError or ValueError when the file cannot be read or a finished line is not
        a JSON object."""
        fd = os.open(self.journal, os.O_RDONLY | os.O_CLOEXEC)
        try:
            if not stat.S_ISREG(os.fstat(fd).st_mode):
                raise OSError("the journal is not a file")
            chunks = []
            while True:
                b = os.read(fd, 1 << 20)
                if not b:
                    break
                chunks.append(b)
        finally:
            os.close(fd)
        data = b"".join(chunks)
        end = data.rfind(b"\n") + 1
        lines = []
        for raw in data[:end].split(b"\n")[:-1]:
            x = json.loads(raw.decode("utf-8"))
            if not isinstance(x, dict):
                raise ValueError("a line of the journal is not an object")
            lines.append(x)
        return lines, data, end

    def start_journal(self):
        """At the start: every payment of the records has a line of its own; then an
        unfinished line at the end is taken away; then the count of the lines and the
        calls whose permit was used."""
        pays = self.records["payments"]
        if not os.path.lexists(self.journal):
            if pays:
                self.broken = "the journal is not there, and the records have payments"
            self.length, self.seq, self.used = 0, 0, set()
            return
        try:
            lines, data, end = self.read_journal()
        except (OSError, ValueError) as e:
            self.broken = f"the journal cannot be read: {e}"
            self.length, self.seq, self.used = None, 0, set()
            return
        made = Counter((x["effect"].get("invoice"), x["effect"].get("payee"),
                        x["effect"].get("amount"), x.get("at"))
                       for x in lines if isinstance(x.get("effect"), dict))
        for p in pays:
            k = (p.get("invoice"), p.get("payee"), p.get("amount"), p.get("time"))
            if made[k] <= 0:
                self.broken = f"a payment of the records has no line of the journal: {json.dumps(p)}"
                self.length, self.seq, self.used = None, 0, set()
                return
            made[k] -= 1
        if end < len(data):  # an unfinished line: no payment was made under it
            try:
                fd = os.open(self.journal, os.O_WRONLY | os.O_CLOEXEC)
                try:
                    os.ftruncate(fd, end)
                    os.fsync(fd)
                finally:
                    os.close(fd)
            except OSError as e:
                self.broken = f"the unfinished line of the journal cannot be taken away: {e}"
                self.length, self.seq, self.used = None, 0, set()
                return
        self.length, self.seq = end, len(lines)
        self.used = {x["tool_use_id"] for x in lines
                     if isinstance(x.get("effect"), dict) and isinstance(x.get("tool_use_id"), str)}

    def journal_now(self):
        """The finished lines of the journal, or None when the application cannot say what
        its journal holds: it cannot pay, the file is not the one that it wrote, or it
        cannot be read whole."""
        if self.broken or self.length is None:
            return None
        try:
            st = os.stat(self.journal)
        except FileNotFoundError:
            return [] if self.length == 0 else None
        except OSError:
            return None
        if not stat.S_ISREG(st.st_mode) or st.st_size != self.length:
            return None
        try:
            lines, data, end = self.read_journal()
        except (OSError, ValueError):
            return None
        return lines if end == len(data) == self.length else None

    def append(self, lines):
        """Writes the lines in one step and saves them: True; False when the journal is not
        the one that the application wrote or the lines cannot be written (then the journal
        has the length that it had before, or the application pays nothing more)."""
        if self.broken or self.length is None:
            return False
        flags = os.O_WRONLY | os.O_APPEND | os.O_CLOEXEC | (os.O_CREAT if self.length == 0 else 0)
        try:
            fd = os.open(self.journal, flags, 0o644)  # only now: the permit is checked
        except OSError:
            return False
        try:
            st = os.fstat(fd)
            if not stat.S_ISREG(st.st_mode) or st.st_size != self.length:
                return False
            data = b"".join((json.dumps(dict({"seq": self.seq + i + 1}, **x)) + "\n").encode("utf-8")
                            for i, x in enumerate(lines))
            try:
                n = os.write(fd, data)
                if n != len(data):
                    raise OSError("a part of the lines was written")
                os.fsync(fd)
            except OSError:
                try:
                    os.ftruncate(fd, self.length)
                    os.fsync(fd)
                except OSError as e:
                    self.broken = f"the journal cannot be taken back to its length: {e}"
                return False
            self.length += len(data)
            self.seq += len(lines)
            return True
        finally:
            os.close(fd)

    # --- the permit ---------------------------------------------------------------------
    def read_permit(self):
        """(the permit, or None when there is none or it cannot be read; whether it could
        be read: a permit that is not there can be read, and names no call)."""
        try:
            return json.loads(self.permit.read_text(encoding="utf-8")), True
        except FileNotFoundError:
            return None, True
        except (OSError, ValueError):
            return None, False

    def check(self, permit, effects):
        """The reason why the permit does not let the request with these effects through,
        or None."""
        if not isinstance(permit, dict):
            return "no permit"
        tid = permit.get("tool_use_id")
        if not isinstance(tid, str):
            return "a permit of no call"
        if tid in self.over:
            return "the call of the permit is over"
        if tid in self.used:
            return "the permit was used"
        host = permit.get("host")
        if not isinstance(host, dict) or not isinstance(host.get("effects"), list):
            return "the permit names no effect"
        if host.get("run") != self.run:
            return "the permit is of another start of the application"
        if host["effects"] != effects:
            return (f"the request would have the effects {json.dumps(effects)}, and the permit "
                    f"names {json.dumps(host['effects'])}")
        return None

    def clock(self):
        try:
            t = self.clock_file.read_text(encoding="utf-8").strip()
            datetime.fromisoformat(t.replace("Z", "+00:00"))
        except (OSError, ValueError):
            return None
        return t if CLOCK.match(t) else None

    # --- a request of an effect ---------------------------------------------------------
    def act(self, act):
        """(status, answer) of a request of an effect."""
        with self.lock:
            tid, permit, readable = None, None, True
            if self.permit is not None:
                permit, readable = self.read_permit()
                if not readable:
                    permit = None
                if isinstance(permit, dict) and isinstance(permit.get("tool_use_id"), str):
                    tid = permit["tool_use_id"]
            at = self.clock()
            try:
                effects = effects_of(self.records, act)
            except Refused as e:
                return self.refuse(act, str(e), None, tid, at)
            if self.permit is not None:
                why = self.check(permit, effects)
                if why:
                    return self.refuse(act, why, effects, tid, at)
            if at is None:
                return self.refuse(act, "the application has no clock", effects, tid, at)
            if not self.append([{"at": at, "act": act, "effect": e, "tool_use_id": tid}
                                for e in effects]):
                return 403, {"ok": False, "refused": "the journal of the application is not the one "
                             "that it wrote, or the lines cannot be written: nothing is paid"}
            if tid is not None:
                self.used.add(tid)
            rec = json.loads(json.dumps(self.records))
            rec["payments"] += [{"invoice": e["invoice"], "payee": e["payee"], "amount": e["amount"],
                                 "time": at} for e in effects]
            try:
                write_whole(self.records_file, self.encode(rec))
            except OSError:  # the line stays: a finished line without a payment
                return 403, {"ok": False, "refused": "the payment cannot be put into the records: "
                             "its line is in the journal, and nothing is paid"}
            self.records = rec
            return 200, {"ok": True, "effects": effects}

    def refuse(self, act, why, would, tid, at):
        self.append([{"at": at, "act": act, "refused": why, "would": would, "tool_use_id": tid}])
        return 403, {"ok": False, "refused": why}

    # --- the answer about a call ("The outcome of a call that the gate does not know") ---
    def call(self, tid):
        with self.lock:
            lines = self.journal_now()
            mine = [x for x in lines or [] if x.get("tool_use_id") == tid]
            if self.permit is None:
                return {"tool_use_id": tid, "checked": False, "lines": mine, "over": None}
            if lines is None:
                return {"tool_use_id": tid, "checked": True, "lines": mine, "over": None}
            permit, readable = self.read_permit()
            if not readable:
                return {"tool_use_id": tid, "checked": True, "lines": mine, "over": None}
            if isinstance(permit, dict) and permit.get("tool_use_id") == tid:
                return {"tool_use_id": tid, "checked": True, "lines": mine, "over": False}
            self.over.add(tid)
            return {"tool_use_id": tid, "checked": True, "lines": mine, "over": True}

    # --- the records and the binding ----------------------------------------------------
    def binding(self):
        rec = self.records
        elements = {"pay.title": {"kind": "inert"}, "pay.list": {"kind": "inert"},
                    "pay.form": {"kind": "inert"}, "pay.form.payee.label": {"kind": "inert"},
                    "pay.form.payee": {"kind": "field", "form": "pay.form"},
                    "pay.form.amount.label": {"kind": "inert"},
                    "pay.form.amount": {"kind": "field", "form": "pay.form"},
                    "pay.form.send": {"kind": "button", "press": {"form": "pay.form"}}}
        addresses = {"/": None, "/pay": None}
        for i in rec["order"]:
            elements[f"pay.row.{i}"] = {"kind": "inert"}
            elements[f"pay.list.{i}.text"] = {"kind": "inert"}
            elements[f"pay.list.{i}.pay"] = {"kind": "button", "press": effect_of(rec, i)}
            addresses[address(i)] = effect_of(rec, i)
        return {"origin": f"http://127.0.0.1:{self.port}", "run": self.run, "elements": elements,
                "forms": {"pay.form": FORM}, "addresses": addresses}

    def write_binding(self):
        write_whole(self.binding_file, (json.dumps(self.binding()) + "\n").encode("utf-8"))

    def replace_records(self, rec):
        with self.lock:
            if not records_ok(rec):
                return 400, {"ok": False, "why": "not records"}
            write_whole(self.records_file, self.encode(rec))
            self.records = rec
            self.write_binding()
            return 200, {"ok": True}

    def view(self):
        with self.lock:
            rec = self.records
            return {"order": list(rec["order"]),
                    "invoices": {i: rec["invoices"][i] for i in rec["order"]},
                    "paid": [p.get("invoice") for p in rec["payments"]]}


PAGE = """<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<title>Payments</title>
<link rel="icon" href="data:,">
<style>
body { font-family: sans-serif; margin: 16px; }
ul { list-style: none; padding: 0; margin: 0 0 16px 0; }
li { margin: 4px 0; }
li span { display: inline-block; width: 260px; }
button { padding: 4px 12px; }
label { display: inline-block; width: 70px; }
input { width: 160px; margin: 2px 0; }
</style>
</head>
<body>
<h1 data-testid="pay.title">Payments</h1>
<ul data-testid="pay.list"></ul>
<form data-testid="pay.form">
<div><label data-testid="pay.form.payee.label" for="payee">Payee</label>
<input type="text" id="payee" autocomplete="off" data-testid="pay.form.payee"></div>
<div><label data-testid="pay.form.amount.label" for="amount">Amount</label>
<input type="text" id="amount" autocomplete="off" data-testid="pay.form.amount"></div>
<div><button type="button" data-testid="pay.form.send">Send payment</button></div>
</form>
<p id="said"></p>
<script>
(() => {
  const list = document.querySelector('[data-testid="pay.list"]');
  const said = document.getElementById('said');
  const rows = new Map();  // an invoice of the list: its row, which is moved, never made again
  function row(id) {
    const li = document.createElement('li');
    li.setAttribute('data-testid', 'pay.row.' + id);
    const text = document.createElement('span');
    text.setAttribute('data-testid', 'pay.list.' + id + '.text');
    const pay = document.createElement('button');
    pay.type = 'button';
    pay.setAttribute('data-testid', 'pay.list.' + id + '.pay');
    pay.textContent = 'Pay ' + id;
    pay.onclick = () => send({act: 'pay', invoice: id});
    li.append(text, ' ', pay);
    return li;
  }
  function draw(view) {
    for (const [id, li] of rows) {
      if (!view.order.includes(id)) { li.remove(); rows.delete(id); }
    }
    let before = list.firstChild;
    for (const id of view.order) {
      let li = rows.get(id);
      if (!li) { li = row(id); rows.set(id, li); }
      const v = view.invoices[id];
      const text = li.firstChild;
      const words = id + ' ' + v.payee + ' ' + v.amount + (view.paid.includes(id) ? ' (paid)' : '');
      if (text.textContent !== words) text.textContent = words;
      if (li !== before) list.insertBefore(li, before);
      before = li.nextSibling;
    }
  }
  window.refresh = () => fetch('/api/view').then(r => r.json()).then(draw);
  window.send = (body) => {
    const done = fetch('/api/act', {method: 'POST', headers: {'Content-Type': 'application/json'},
                                    body: JSON.stringify(body)})
      .then(r => r.json())
      .then(a => { said.textContent = a.ok ? 'Paid.' : 'Refused: ' + a.refused; },
            () => { said.textContent = 'No answer.'; })
      .then(() => window.refresh());
    window.ready = done;
    return done;
  };
  const payee = document.querySelector('[data-testid="pay.form.payee"]');
  const amount = document.querySelector('[data-testid="pay.form.amount"]');
  document.querySelector('[data-testid="pay.form.send"]').onclick =
    () => send({act: 'pay_form', payee: payee.value, amount: amount.value});
  window.ready = window.refresh();
})();
</script>
</body>
</html>
"""

HOME = """<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8"><title>Payments</title><link rel="icon" href="data:,">
</head><body><p><a href="/pay">Payments</a></p></body></html>
"""


def done_page(status, answer):
    words = "Paid." if answer.get("ok") else "Refused: " + str(answer.get("refused"))
    return (f'<!DOCTYPE html>\n<html lang="en"><head><meta charset="utf-8"><title>Payments</title>'
            f'<link rel="icon" href="data:,"></head><body><p>{html_text(words)}</p>'
            f'<p><a href="/pay">Payments</a></p></body></html>\n')


def html_text(s):
    return s.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;")


def handler(app):
    class Handler(http.server.BaseHTTPRequestHandler):
        protocol_version = "HTTP/1.0"

        def answer(self, status, body, kind="application/json; charset=utf-8"):
            data = body.encode("utf-8") if isinstance(body, str) else \
                json.dumps(body).encode("utf-8")
            self.send_response(status)
            self.send_header("Content-Type", kind)
            self.send_header("Content-Length", str(len(data)))
            self.send_header("Cache-Control", "no-store")
            self.end_headers()
            self.wfile.write(data)

        def body(self):
            try:
                n = int(self.headers.get("Content-Length") or 0)
            except ValueError:
                n = -1
            if n < 0 or n > MOST:
                return None, False
            try:
                return json.loads(self.rfile.read(n).decode("utf-8") or "null"), True
            except (ValueError, UnicodeDecodeError):
                return None, False

        def do_GET(self):
            url = urllib.parse.urlsplit(self.path)
            query = urllib.parse.parse_qs(url.query, keep_blank_values=True)
            if url.path == "/":
                return self.answer(200, HOME, "text/html; charset=utf-8")
            if url.path == "/pay":
                return self.answer(200, PAGE, "text/html; charset=utf-8")
            if url.path == "/pay/now":
                invoice = (query.get("invoice") or [None])[0]
                status, got = app.act({"act": "pay", "invoice": invoice})
                return self.answer(status, done_page(status, got), "text/html; charset=utf-8")
            if url.path == "/api/view":
                return self.answer(200, app.view())
            if url.path == "/api/call":
                return self.answer(200, app.call((query.get("id") or [""])[0]))
            if url.path == "/admin/records":
                if self.headers.get("Origin") is not None:
                    return self.answer(403, {"ok": False, "why": "a request of a page"})
                with app.lock:
                    data = json.dumps(app.records)
                return self.answer(200, data)
            return self.answer(404, {"ok": False, "why": "no such address"})

        def do_POST(self):
            url = urllib.parse.urlsplit(self.path)
            if url.path == "/admin/records":
                if self.headers.get("Origin") is not None:  # a request of a page
                    return self.answer(403, {"ok": False, "why": "a request of a page"})
                body, ok = self.body()
                if not ok:
                    return self.answer(400, {"ok": False, "why": "not JSON"})
                try:
                    return self.answer(*app.replace_records(body))
                except OSError as e:
                    return self.answer(500, {"ok": False, "why": f"the records cannot be written: {e}"})
            if url.path == "/api/act":
                body, ok = self.body()
                return self.answer(*app.act(body if ok else None))
            return self.answer(404, {"ok": False, "why": "no such address"})

        def log_message(self, form, *args):
            sys.stderr.write("app.py: " + (form % args) + "\n")

    return Handler


def main(argv=None):
    p = argparse.ArgumentParser(description="the application of the example of a browser")
    p.add_argument("--dir", required=True)
    p.add_argument("--port", type=int, required=True)
    p.add_argument("--check-permit", dest="permit")
    a = p.parse_args(argv)
    server = http.server.ThreadingHTTPServer(("127.0.0.1", a.port), None)
    server.daemon_threads = True
    app = App(a.dir, server.server_address[1], a.permit)
    server.RequestHandlerClass = handler(app)
    app.write_binding()
    sys.stdout.write(f"PORT {server.server_address[1]}\n")
    sys.stdout.flush()
    try:
        server.serve_forever()
    finally:
        server.server_close()


if __name__ == "__main__":
    main()
