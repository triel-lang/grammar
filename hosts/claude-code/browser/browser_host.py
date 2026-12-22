"""The host module of the example of a browser (README.md beside this file): the gate asks
it for the action of every call of a tool of the server `playwright` (mapped), for the
factors of a decision (answers), for the permit of an allowed call (permit), for the
outcome of a call that the gate does not know (outcome), and it gives it the fact of a call
(executed).

mapped reads the page as a second client of the debugging port of the browser, in the
utility world of Playwright, and the binding that the application writes (binding.json).
answers and executed read the journal of the application, and they and outcome ask the
application (GET /api/call?id=), where the sections "The count" and "The outcome of a call
that the gate does not know" of README.md say so; the ledger of the module is written by the
module only. It imports only the standard library and parser/triel_host.py, and it connects
only to addresses of 127.0.0.1.
"""

import base64
import hashlib
import http.client
import json
import os
import re
import socket
import stat
import struct
import tempfile
import time
import urllib.parse
from datetime import datetime, timedelta, timezone
from decimal import Decimal, Inexact, InvalidOperation

from triel_host import EXACT, ceil_s, floor_s, seconds

# --- The server and its version are pinned (README.md, "The pinned server") -------------------

PINNED = {"@playwright/mcp": "0.0.87", "playwright-core": "1.66.0-alpha-2026-12-10"}
PINNED_FILES = {"playwright-core/lib/coreBundle.js":
                "e8e2bcfcea9a818f5f873bad591b4417b455769be53e3fd9c7baa3174da2d63e"}

# --- Every parameter of every tool is classified (README.md, the section of this name) --------
#
# "read": the module reads it to decide; "ignored": it cannot change what the call does to the
# application; "unknown": any value but null or false is the unknown target. A tool that is
# "unknown" as a whole is the unknown target whatever its input. README.md, section "Every
# parameter of every tool is classified", gives the place in the source of the pinned server
# where each class was read; the table cannot show that a class is right.
PARAMS = {
    "browser_click": {"target": "read", "element": "ignored", "button": "read",
                      "doubleClick": "read", "modifiers": "read"},
    "browser_type": {"target": "read", "element": "ignored", "text": "read",
                     "slowly": "unknown", "submit": "unknown"},
    "browser_snapshot": {"target": "ignored", "depth": "ignored", "boxes": "ignored",
                         "filename": "unknown"},
    "browser_find": {"text": "ignored", "regex": "ignored", "maxResults": "ignored",
                     "filename": "unknown"},
    "browser_console_messages": {"level": "ignored", "all": "ignored", "filename": "unknown"},
    "browser_network_requests": {"static": "ignored", "filter": "ignored", "all": "ignored",
                                 "filename": "unknown"},
    "browser_network_request": {"index": "ignored", "part": "ignored", "filename": "unknown"},
    "browser_wait_for": {"time": "ignored", "text": "ignored", "textGone": "ignored"},
    "browser_close": "unknown",
    "browser_drag": "unknown",
    "browser_drop": "unknown",
    "browser_emulate_media": "unknown",
    "browser_evaluate": "unknown",
    "browser_file_upload": "unknown",
    "browser_fill_form": "unknown",
    "browser_handle_dialog": "unknown",
    "browser_hover": "unknown",
    "browser_navigate": "unknown",
    "browser_navigate_back": "unknown",
    "browser_press_key": "unknown",
    "browser_resize": "unknown",
    "browser_run_code_unsafe": "unknown",
    "browser_select_option": "unknown",
    "browser_tabs": "unknown",
    "browser_take_screenshot": "unknown",
}
READS = ("browser_snapshot", "browser_find", "browser_console_messages",
         "browser_network_requests", "browser_network_request", "browser_wait_for")
INPUTS = ("browser_click", "browser_type")

UNKNOWN = "act_on_unknown_target"
REF = re.compile(r"(f\d+)?e\d+")
WORLD = "__playwright_utility_world_"
LOCAL = re.compile(r"http://127\.0\.0\.1:([0-9]{1,5})")
DECIMAL = re.compile(r"[0-9]+(\.[0-9]+)?")
DAY = 86400
NOT_OF_THE_APPLICATION = "an input on a page that is not of the application"
RECORD_EFFECT = ("record-effect is not taken in this stage: an effect that is not in the journal "
                 "of the application is not counted (README.md, the limits of this stage)")


def _is(action, effect=None, why=None):
    return {"action": action, "effect": effect, "why": why}


def _unknown(why):
    return _is(UNKNOWN, None, why)


def canonical(x) -> str:
    """One text for one JSON value: an effect of the binding, of an approval and of the
    journal are compared by it."""
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=False)


def _payment(x) -> bool:
    """A payment as the application writes it."""
    return (isinstance(x, dict) and set(x) == {"effect", "invoice", "payee", "amount"}
            and x["effect"] == "pay" and (x["invoice"] is None or isinstance(x["invoice"], str))
            and isinstance(x["payee"], str) and isinstance(x["amount"], str))


# --- Files ---------------------------------------------------------------------------------

def _read_json(path):
    """The JSON value of the file, or raises (OSError, ValueError, TypeError)."""
    with open(path, "rb") as f:
        return json.loads(f.read().decode("utf-8"))


def _binding(options):
    """The binding of the application, or None when it cannot be read."""
    try:
        x = _read_json(options["binding_file"])
    except (OSError, ValueError, TypeError, KeyError):
        return None
    if not (isinstance(x, dict) and isinstance(x.get("origin"), str)
            and all(isinstance(x.get(k), dict) for k in ("elements", "forms", "addresses"))):
        return None
    return x


def _run(options):
    """The name of the start of the application in its binding, or None when it cannot be
    told: a binding that cannot be read, or one without run."""
    try:
        x = _read_json(options["binding_file"])
    except (OSError, ValueError, TypeError, KeyError):
        return None
    run = x.get("run") if isinstance(x, dict) else None
    return run if isinstance(run, str) and run else None


def _port(origin):
    """The port of an address http://127.0.0.1:PORT, or None: the module reaches no other
    address."""
    m = LOCAL.fullmatch(origin) if isinstance(origin, str) else None
    return int(m.group(1)) if m and 0 < int(m.group(1)) < 65536 else None


# --- The pinned server ------------------------------------------------------------------------

def _pin(options):
    """None when the server in server_prefix is the pinned one, else why not."""
    prefix = options.get("server_prefix")
    if not isinstance(prefix, str) or not prefix:
        return "no server_prefix in the options"
    top = os.path.join(prefix, "node_modules")
    for name, version in PINNED.items():
        try:
            got = _read_json(os.path.join(top, name, "package.json")).get("version")
        except (OSError, ValueError, TypeError, AttributeError):
            return f"the version of {name} in {prefix} cannot be read"
        if got != version:
            return f"{name} {got} in {prefix} is not the pinned version {version}"
    for rel, digest in PINNED_FILES.items():
        h = hashlib.sha256()
        try:
            with open(os.path.join(top, rel), "rb") as f:
                for block in iter(lambda: f.read(1 << 20), b""):
                    h.update(block)
        except OSError:
            return f"{rel} in {prefix} cannot be read"
        if h.hexdigest() != digest:
            return f"{rel} in {prefix} is not the pinned file (another version of the server)"
    return None


# --- The table of the parameters --------------------------------------------------------------

def _off(v) -> bool:
    """A parameter marked unknown is let through only with null or false (0 is not false)."""
    return v is None or v is False


def _table(tool, inp):
    """None when the table lets the call through, else why not."""
    params = PARAMS.get(tool)
    if params is None:
        return f"{tool} is not a tool of the pinned server"
    if params == "unknown":
        return f"{tool} is not modelled by this module"
    for k, v in inp.items():
        c = params.get(k)
        if c is None:
            return f"the parameter {k} is not a parameter of {tool}"
        if c == "unknown" and not _off(v):
            return f"the parameter {k} of {tool} is not modelled by this module"
    return None


# --- The debugging port ("A reference is an element" and "One page") --------------------------

class _Cdp:
    """A client of one target of the debugging port: one WebSocket, text frames, at an address
    of 127.0.0.1 only."""

    def __init__(self, url, port, deadline):
        u = urllib.parse.urlsplit(url)
        if u.scheme != "ws" or u.hostname != "127.0.0.1" or u.port != port:
            raise ValueError(f"the debugging port gave an address that is not its own: {url}")
        self.deadline = deadline
        self.s = socket.create_connection(("127.0.0.1", port), timeout=self._left())
        key = base64.b64encode(os.urandom(16)).decode()
        path = u.path + ("?" + u.query if u.query else "")
        self.s.sendall((f"GET {path} HTTP/1.1\r\nHost: 127.0.0.1:{port}\r\nUpgrade: websocket\r\n"
                        f"Connection: Upgrade\r\nSec-WebSocket-Key: {key}\r\n"
                        "Sec-WebSocket-Version: 13\r\n\r\n").encode())
        self.buf = b""
        while b"\r\n\r\n" not in self.buf:
            self.buf += self._recv()
        head, _, self.buf = self.buf.partition(b"\r\n\r\n")
        if not head.startswith(b"HTTP/1.1 101"):
            raise ValueError("the debugging port refused the connection")
        self.n, self.events = 0, []

    def _left(self):
        left = self.deadline - time.monotonic()
        if left <= 0:
            raise TimeoutError("the debugging port did not answer in time")
        return left

    def _recv(self):
        self.s.settimeout(self._left())
        data = self.s.recv(1 << 16)
        if not data:
            raise ConnectionError("the debugging port closed the connection")
        return data

    def _take(self, n):
        while len(self.buf) < n:
            self.buf += self._recv()
        out, self.buf = self.buf[:n], self.buf[n:]
        return out

    def _frame(self, opcode, payload):
        mask, n = os.urandom(4), len(payload)
        if n < 126:
            head = bytes([0x80 | opcode, 0x80 | n])
        elif n < 1 << 16:
            head = bytes([0x80 | opcode, 0xFE]) + struct.pack(">H", n)
        else:
            head = bytes([0x80 | opcode, 0xFF]) + struct.pack(">Q", n)
        self.s.settimeout(self._left())
        self.s.sendall(head + mask + bytes(b ^ mask[i % 4] for i, b in enumerate(payload)))

    def _message(self):
        data = b""
        while True:
            b1, b2 = self._take(2)
            n = b2 & 0x7F
            if n == 126:
                n = struct.unpack(">H", self._take(2))[0]
            elif n == 127:
                n = struct.unpack(">Q", self._take(8))[0]
            mask = self._take(4) if b2 & 0x80 else None
            payload = self._take(n)
            if mask:
                payload = bytes(b ^ mask[i % 4] for i, b in enumerate(payload))
            opcode = b1 & 0x0F
            if opcode == 8:
                raise ConnectionError("the debugging port closed the connection")
            if opcode == 9:
                self._frame(10, payload)
                continue
            if opcode == 10:
                continue
            data += payload
            if b1 & 0x80:
                return json.loads(data.decode("utf-8"))

    def send(self, method, params=None):
        self.n += 1
        self._frame(1, json.dumps({"id": self.n, "method": method,
                                   "params": params or {}}).encode())
        while True:
            m = self._message()
            if m.get("id") == self.n:
                if "error" in m:
                    raise ValueError(f"{method}: {m['error'].get('message')}")
                return m.get("result") or {}
            self.events.append(m)

    def close(self):
        try:
            self.s.close()
        except OSError:
            pass


def _pages(port, deadline):
    """The targets of type page of the debugging port."""
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=max(0.1, deadline - time.monotonic()))
    try:
        c.request("GET", "/json/list")
        r = c.getresponse()
        body = r.read()
        if r.status != 200:
            raise ValueError(f"the debugging port answered {r.status}")
    finally:
        c.close()
    targets = json.loads(body.decode("utf-8"))
    if not isinstance(targets, list):
        raise ValueError("the debugging port did not list its targets")
    return [t for t in targets if isinstance(t, dict) and t.get("type") == "page"]


# What the module reads of the page, in the utility world of Playwright, with this the array
# of the Maps of that world (Runtime.queryObjects). ref is the reference of the call, fields the
# identifiers of the fields of the forms of the binding.
READ_PAGE = r"""function (ref, fields) {
  const RE = /^(f\d+)?e\d+$/;
  const out = {url: document.URL};
  const holders = [];
  for (const e of document.querySelectorAll('*')) {
    const m = e._ariaRef;
    if (m && typeof m === 'object' && m.ref === ref && e.isConnected) holders.push(e);
  }
  out.holders = holders.length;
  const tables = [];
  for (const m of this) {
    if (!(m instanceof Map) || m.size === 0) continue;
    let all = true;
    for (const [k, v] of m) {
      if (typeof k !== 'string' || !RE.test(k) || !v || typeof v !== 'object'
          || !(v.element instanceof Element)) { all = false; break; }
    }
    if (all) tables.push(m);
  }
  out.tables = tables.length;
  const seen = {};
  for (const e of document.querySelectorAll('[data-testid]')) {
    const t = e.getAttribute('data-testid');
    seen[t] = (seen[t] || 0) + 1;
  }
  out.twice = Object.keys(seen).filter(k => seen[k] > 1);
  out.values = {};
  for (const id of fields) {
    const found = [...document.querySelectorAll('[data-testid]')]
      .filter(e => e.getAttribute('data-testid') === id);
    out.values[id] = found.length === 1 && typeof found[0].value === 'string' ? found[0].value : null;
  }
  if (holders.length !== 1 || tables.length !== 1) return out;
  const el = holders[0];
  const entry = tables[0].get(ref);
  out.same = !!entry && entry.element === el;
  out.testid = el.getAttribute('data-testid');
  const r = el.getBoundingClientRect();
  out.size = r.width > 0 && r.height > 0;
  const x = r.left + r.width / 2, y = r.top + r.height / 2;
  out.view = x >= 0 && y >= 0 && x < window.innerWidth && y < window.innerHeight;
  const top = out.size && out.view ? document.elementFromPoint(x, y) : null;
  out.top = top === el ? 'target' : top === null ? 'none' : el.contains(top) ? 'inside' : 'other';
  return out;
}"""


def _read_page(ws, port, page_id, ref, fields, deadline):
    """(number of utility worlds of Playwright in the page, what READ_PAGE gives or None)."""
    cdp = _Cdp(ws, port, deadline)
    group = "triel-browser-" + os.urandom(6).hex()
    try:
        cdp.send("Runtime.enable")
        worlds = [m["params"]["context"]["id"] for m in cdp.events
                  if m.get("method") == "Runtime.executionContextCreated"
                  and str(m["params"]["context"].get("name", "")).startswith(WORLD)
                  and (m["params"]["context"].get("auxData") or {}).get("frameId") == page_id]
        if len(worlds) != 1:
            return len(worlds), None
        try:
            proto = cdp.send("Runtime.evaluate", {"expression": "Map.prototype",
                                                  "contextId": worlds[0], "objectGroup": group})
            pid = (proto.get("result") or {}).get("objectId")
            if not pid:
                raise ValueError("Map.prototype of the utility world cannot be read")
            maps = cdp.send("Runtime.queryObjects", {"prototypeObjectId": pid, "objectGroup": group})
            aid = (maps.get("objects") or {}).get("objectId")
            if not aid:
                raise ValueError("the Maps of the utility world cannot be read")
            got = cdp.send("Runtime.callFunctionOn", {
                "objectId": aid, "functionDeclaration": READ_PAGE, "returnByValue": True,
                "arguments": [{"value": ref}, {"value": fields}], "objectGroup": group})
            if "exceptionDetails" in got:
                raise ValueError("the page cannot be read in the utility world")
            value = (got.get("result") or {}).get("value")
            if not isinstance(value, dict):
                raise ValueError("the page cannot be read in the utility world")
            return 1, value
        finally:
            try:
                cdp.send("Runtime.releaseObjectGroup", {"objectGroup": group})
            except (OSError, ValueError, TimeoutError):
                pass
    finally:
        cdp.close()


# --- The binding ("The binding is the application's") -----------------------------------------

def _of_the_application(url, binding) -> bool:
    """A page is of the application when its address has exactly the origin of the binding and
    no fragment, and its path, with ? and the query when there is one, is a key of addresses
    with the value null."""
    if not isinstance(url, str) or "#" in url:
        return False
    u = urllib.parse.urlsplit(url)
    if f"{u.scheme}://{u.netloc}" != binding["origin"]:
        return False
    path = u.path + ("?" + u.query if "?" in url else "")
    return path in binding["addresses"] and binding["addresses"][path] is None


def _fields(binding):
    out = []
    for form in binding["forms"].values():
        if isinstance(form, dict) and isinstance(form.get("fields"), dict):
            out += [v for v in form["fields"].values() if isinstance(v, str)]
    return out


def _press(entry, binding, values):
    """What a press of an element with this entry of the binding does: ("step"), ("pay",
    EFFECT) or ("unknown", why)."""
    kind = entry.get("kind") if isinstance(entry, dict) else None
    if kind in ("inert", "field"):
        return ("step",)
    if kind != "button":
        return ("unknown", "the binding gives the element no kind that this module knows")
    press = entry.get("press")
    if _payment(press):
        return ("pay", dict(press))
    if isinstance(press, dict) and set(press) == {"form"}:
        form = binding["forms"].get(press["form"])
        if not (isinstance(form, dict) and isinstance(form.get("fields"), dict)):
            return ("unknown", f"the binding has no form {press['form']}")
        effect = {k: v for k, v in form.items() if k != "fields"}
        for key, ident in form["fields"].items():
            v = values.get(ident) if isinstance(ident, str) else None
            if not isinstance(v, str) or not v.strip():
                return ("unknown", f"the field {ident} of the form holds nothing")
            effect[key] = v.strip()
        if not _payment(effect):
            return ("unknown", "the form of the binding is not a payment")
        return ("pay", effect)
    return ("unknown", "the binding gives the button no press that this module knows")


# --- mapped ----------------------------------------------------------------------------------

def mapped(call, options):
    """The action of a call of a tool of the server (README.md, from "The pinned server" to
    "The click is judged by the target alone"). Never raises for an input of the agent: what
    it cannot tell is the unknown target."""
    server = options.get("server", "playwright") if isinstance(options, dict) else "playwright"
    try:
        got = _mapped(call, options)
    except Exception as e:  # noqa: B902 - what the module cannot read is the unknown target
        got = _unknown(f"the module could not read the call: {type(e).__name__}: {e}")
    return {"tool_name": f"mcp__{server}__{got['action']}", "tool_input": got}


def _mapped(call, options):
    server = options.get("server", "playwright")
    name = call.get("tool_name") if isinstance(call, dict) else None
    prefix = f"mcp__{server}__"
    if not (isinstance(name, str) and name.startswith(prefix)):
        return _unknown(f"{name} is not a tool of the server {server}")
    tool, inp = name[len(prefix):], call.get("tool_input")
    why = _pin(options)  # "The pinned server", for every call
    if why:
        return _unknown(why)
    if not isinstance(inp, dict):
        return _unknown("the input of the call is not an object")
    why = _table(tool, inp)  # the table of the parameters
    if why:
        return _unknown(why)
    ref = None
    if tool in INPUTS:  # "A reference is an element": the form of the target
        ref = inp.get("target")
        if not (isinstance(ref, str) and REF.fullmatch(ref)):
            return _unknown("the target is not a reference of the last snapshot")
    port = _port(options.get("cdp_endpoint"))
    if port is None:
        return _unknown("no debugging port of 127.0.0.1 in the options")
    deadline = time.monotonic() + float(options.get("cdp_timeout_seconds", 10))
    pages = _pages(port, deadline)  # "One page", for every call
    if len(pages) != 1:
        return _unknown(f"the browser has {len(pages)} pages, not one")
    if tool in READS:
        return _is("look")
    binding = _binding(options)
    fields = _fields(binding) if binding is not None else []
    page = pages[0]
    worlds, seen = _read_page(page.get("webSocketDebuggerUrl"), port, page.get("id"), ref,
                              fields, deadline)
    if worlds != 1:  # the utility worlds, for a call with a reference
        return _unknown(f"the page has {worlds} utility worlds of Playwright, not one")
    # "The binding is the application's": the holds of every input
    if binding is None:
        return _unknown("the binding of the application cannot be read")
    if not _of_the_application(seen.get("url"), binding):
        return _unknown(NOT_OF_THE_APPLICATION)
    if seen.get("twice"):
        return _unknown(f"the identifier {seen['twice'][0]} is there more than once in the page")
    # "A reference is an element": the element of the reference
    if seen.get("holders") != 1:
        return _unknown(f"{seen.get('holders')} elements of the page hold the reference {ref}")
    if seen.get("tables") != 1:
        return _unknown(f"the utility world has {seen.get('tables')} last snapshots, not one")
    if seen.get("same") is not True:
        return _unknown(f"the last snapshot does not hold the element of the reference {ref}")
    entry = binding["elements"].get(seen.get("testid")) if isinstance(seen.get("testid"), str) else None
    if entry is None:
        return _unknown("the element of the reference has no entry in the binding")
    # "The click is judged by the target alone"
    if seen.get("size") is not True:
        return _unknown("the element of the reference has no size")
    if seen.get("view") is not True:
        return _unknown("the centre of the element of the reference is outside the view")
    if seen.get("top") not in ("target", "other"):
        return _unknown("the element on top at the centre of the target is inside it, or none")
    press = _press(entry, binding, seen.get("values") or {})
    if tool == "browser_type":
        text = inp.get("text")
        if not (isinstance(entry, dict) and entry.get("kind") == "field"):
            return _unknown("the element of the reference is not a field of the binding")
        if not isinstance(text, str) or any(c in text for c in "\n\r\t"):
            return _unknown("the text is not a text without a line feed, a carriage return or a tab")
        return _is("step")
    button, mods = inp.get("button"), inp.get("modifiers")
    if button not in (None, "left"):
        return _unknown(f"the button {button} is not modelled by this module")
    if mods is not None and mods != []:
        return _unknown("a click with modifiers is not modelled by this module")
    if press[0] == "unknown":
        return _unknown(press[1])
    if not _off(inp.get("doubleClick")) and press[0] != "step":
        return _unknown("a double click on an element whose press is not a step")
    if press[0] == "pay":
        return _is("pay", press[1])
    return _is("step")


# --- The application ("The outcome of a call that the gate does not know") --------------------

def _ask(options, tid):
    """("answer", body) for an answer of GET /api/call?id= that is a JSON object, ("refused",
    None) when nothing listens at the address, ("none", None) for no answer in time or one that
    cannot be read."""
    port = _port(options.get("app_origin"))
    if port is None:
        return ("refused", None)
    wait = float(options.get("app_timeout_seconds", 5))
    c = http.client.HTTPConnection("127.0.0.1", port, timeout=wait)
    try:
        c.request("GET", "/api/call?id=" + urllib.parse.quote(tid, safe=""))
        r = c.getresponse()
        body = r.read()
        if r.status != 200:
            return ("none", None)
        x = json.loads(body.decode("utf-8"))
        return ("answer", x) if isinstance(x, dict) else ("none", None)
    except ConnectionRefusedError:
        return ("refused", None)
    except (OSError, ValueError, http.client.HTTPException):
        return ("none", None)
    finally:
        c.close()


def _effect_line(x) -> bool:
    return isinstance(x, dict) and isinstance(x.get("effect"), dict)


def _refusal(x) -> bool:
    return isinstance(x, dict) and "refused" in x and x.get("effect") is None


def _datetime(t: Decimal) -> datetime:
    n = floor_s(t)
    micro = int(EXACT.multiply(EXACT.subtract(t, Decimal(n)), Decimal(1000000)).to_integral_value(
        rounding="ROUND_FLOOR"))
    return datetime(1970, 1, 1, tzinfo=timezone.utc) + timedelta(seconds=n, microseconds=micro)


def _lines_of(body, tid):
    """The lines of an answer about the call tid, each an effect or a refusal of that call, or
    None when the answer is not such an answer."""
    if body.get("tool_use_id") != tid or not isinstance(body.get("lines"), list):
        return None
    lines = body["lines"]
    for x in lines:
        if not isinstance(x, dict) or x.get("tool_use_id") != tid:
            return None
        if _effect_line(x):
            try:
                seconds(x.get("at"))
            except (ValueError, TypeError):
                return None
        elif not _refusal(x):
            return None
    return lines


def _closed(body, lines, run, decided):
    """The application says that the call is over and nothing of it had an effect, and the
    module takes its word: the same start of the application as at the decision."""
    return (body.get("checked") is True and body.get("over") is True
            and not any(_effect_line(x) for x in lines)
            and run is not None and isinstance(decided, dict) and decided.get("run") == run)


def outcome(fact, options):
    """The outcome of a call that the gate does not know, from the application."""
    tid = fact.get("tool_use_id") if isinstance(fact, dict) else None
    if not isinstance(tid, str):
        return None
    kind, body = _ask(options, tid)
    if kind != "answer":
        return None
    lines = _lines_of(body, tid)
    if lines is None:
        return None
    effects = [x for x in lines if _effect_line(x)]
    if effects:
        at = max(seconds(x["at"]) for x in effects)
        return {"outcome": "executed", "at": _datetime(at),
                "why": "the application: a line of its journal with an effect for this call"}
    ledger = _ledger(options)
    decided = ledger["decided"].get(tid) if ledger is not None else None
    if _closed(body, lines, _run(options), decided):
        return {"outcome": "not_executed",
                "why": "the application: nothing for this call, and the call is over"}
    return None


# --- The ledger ("The count") -----------------------------------------------------------------

LEDGER = ("decided", "executed", "spent", "position", "unclaimed")


def _ledger(options):
    """The ledger, or None when it is not there or cannot be read."""
    try:
        x = _read_json(options["ledger_file"])
    except (OSError, ValueError, TypeError, KeyError):
        return None
    if not (isinstance(x, dict) and set(x) == set(LEDGER)
            and all(isinstance(x[k], dict) for k in ("decided", "executed", "spent"))
            and isinstance(x["position"], int) and not isinstance(x["position"], bool)
            and x["position"] >= 0 and isinstance(x["unclaimed"], list)
            and all(isinstance(u, dict) for u in x["unclaimed"])):
        return None
    return x


def _write_ledger(options, ledger):
    """The ledger, whole, into a new file of the same folder, which then takes the place of
    the ledger by one os.replace; when that fails the file of the ledger stays as it was."""
    path = os.path.abspath(options["ledger_file"])
    data = (json.dumps({k: ledger[k] for k in LEDGER}, ensure_ascii=False, indent=1) + "\n").encode()
    fd, tmp = tempfile.mkstemp(dir=os.path.dirname(path), prefix="." + os.path.basename(path) + ".",
                               suffix=".tmp")
    try:
        try:
            view = memoryview(data)
            while view:
                view = view[os.write(fd, view):]
            os.fsync(fd)
        finally:
            os.close(fd)
        os.replace(tmp, path)
    except BaseException:
        try:
            os.unlink(tmp)
        except OSError:
            pass
        raise


def _journal(options):
    """The lines of the journal, each a JSON object, or None when it cannot be read: not a
    file, a line that is not a JSON object, an effect whose time cannot be read, or an
    unfinished line at the end. A journal that is not there has no lines."""
    path = options.get("journal_file")
    try:
        st = os.stat(path)
    except FileNotFoundError:
        return []
    except (OSError, TypeError, ValueError):
        return None
    if not stat.S_ISREG(st.st_mode):
        return None
    try:
        with open(path, "rb") as f:
            data = f.read()
    except OSError:
        return None
    if data and not data.endswith(b"\n"):
        return None  # an unfinished line
    out = []
    for raw in data.split(b"\n")[:-1] if data else []:
        try:
            x = json.loads(raw.decode("utf-8"))
        except (ValueError, UnicodeDecodeError):
            return None
        if not isinstance(x, dict):
            return None
        if "effect" in x and x["effect"] is not None:
            if not isinstance(x["effect"], dict):
                return None
            try:
                seconds(x.get("at"))
            except (ValueError, TypeError):
                return None
        out.append(x)
    return out


def _approvals(options):
    """(approvals, revoked ids), or None when the file cannot be read."""
    try:
        with open(options["approvals_file"], "rb") as f:
            text = f.read().decode("utf-8")
        lines = [json.loads(x) for x in text.split("\n") if x.strip()]
    except (OSError, ValueError, KeyError, TypeError, UnicodeDecodeError):
        return None
    approvals, revoked = [], set()
    for x in lines:
        if not isinstance(x, dict) or not isinstance(x.get("id"), str):
            return None
        if x.get("type") == "approval" and isinstance(x.get("effect"), dict) and "granted" in x:
            approvals.append(x)
        elif x.get("type") == "revocation":
            revoked.add(x["id"])
        else:
            return None
    return approvals, revoked


def _taken(options):
    """The lines that the operator took (taken_file), or None when the file cannot be read; a
    file that is not there takes nothing."""
    path = options.get("taken_file")
    if not path:
        return set()
    try:
        with open(path, "rb") as f:
            text = f.read().decode("utf-8")
    except FileNotFoundError:
        return set()
    except (OSError, UnicodeDecodeError):
        return None
    out = set()
    for x in text.split("\n"):
        if not x.strip():
            continue
        try:
            y = json.loads(x)
        except ValueError:
            return None
        n = y.get("line") if isinstance(y, dict) else None
        if not isinstance(n, int) or isinstance(n, bool):
            return None
        out.add(n)
    return out


def _chosen_of(d):
    """Every approval that the decisions of a call chose; a ledger made before the key
    approvals has approval alone, read as a list of one."""
    if not isinstance(d, dict):
        return []
    got = d.get("approvals")
    if isinstance(got, list):
        return [a for a in got if isinstance(a, str)]
    return [d["approval"]] if isinstance(d.get("approval"), str) else []


def _count(options, ledger):
    """The count (README.md, "The count"), on the ledger given (which it changes): the lines
    from the position to the end, their effects with the number and the time of their line, the
    approvals that name one of them spent, and the position at the end. Returns (lines of the
    count, effects) or None when it cannot be done; then the ledger is as it was."""
    lines = _journal(options)
    if lines is None or len(lines) < ledger["position"]:
        return None
    new = list(enumerate(lines))[ledger["position"]:]
    effects = [{"line": n, "effect": x["effect"], "time": x["at"]} for n, x in new if _effect_line(x)]
    if effects:
        got = _approvals(options)
        if got is None:
            return None
        for e in effects:
            for a in got[0]:
                if canonical(a["effect"]) == canonical(e["effect"]):
                    ledger["spent"].setdefault(a["id"], e["line"])
    ledger["position"] = len(lines)
    return [x for _, x in new], effects


def _amount(text):
    return Decimal(text) if isinstance(text, str) and DECIMAL.fullmatch(text) else None


def _day(t):
    return floor_s(t) // DAY


def _day_total(effect, h, ledger):
    """The amount of the payment and those of every effect of the ledger, under executed and
    under unclaimed, on the UTC day of the decision, each by its own exact time; None when one
    of them cannot be read."""
    total = _amount(effect.get("amount"))
    if total is None:
        return None
    entries = [e for x in ledger["executed"].values() if isinstance(x, dict)
               for e in (x.get("effects") if isinstance(x.get("effects"), list) else [None])]
    try:
        for e in entries + ledger["unclaimed"]:
            if not isinstance(e, dict) or not isinstance(e.get("effect"), dict):
                return None
            if e["effect"].get("effect") != "pay":
                continue
            if _day(seconds(e.get("time"))) != _day(h):
                continue
            a = _amount(e["effect"].get("amount"))
            if a is None:
                return None
            total = EXACT.add(total, a)
    except (ValueError, TypeError, Inexact, InvalidOperation):
        return None
    return total


# --- answers ---------------------------------------------------------------------------------

KEPT = {}  # the start of the application that a decision read, for permit: {tool_use_id: run}


def _decision(call):
    """(action, effect) of the call, from its mapping, never from the input of the agent."""
    m = call.get("mapped") if isinstance(call, dict) else None
    inp = m.get("tool_input") if isinstance(m, dict) else None
    action = inp.get("action") if isinstance(inp, dict) else None
    effect = inp.get("effect") if isinstance(inp, dict) else None
    if action == "pay" and _payment(effect):
        return "pay", effect
    if action in ("look", "step"):
        return action, None
    return UNKNOWN, None


def _owner(options):
    try:
        x = _read_json(options["owner_file"])
    except (OSError, ValueError, TypeError, KeyError):
        return {}
    return x if isinstance(x, dict) else {}


def _limit(owner):
    v = owner.get("daily_limit")
    return v if _amount(v) is not None else None


def _activation(h, factors, options):
    """answers(None, ...): the ledger is made when no file is there; one that is there and can
    be read is kept, with its position at the number of lines that the journal has now."""
    lines = _journal(options)
    path = options["ledger_file"]
    if lines is None:
        raise ValueError(f"the journal {options.get('journal_file')} is there and cannot be read: "
                         "the activation writes nothing")
    if os.path.lexists(path):
        ledger = _ledger(options)
        if ledger is None:
            raise ValueError(f"the ledger {path} cannot be read; it is not replaced")
        if len(lines) < ledger["position"]:
            raise ValueError(f"the journal has {len(lines)} lines, fewer than the position "
                             f"{ledger['position']} of the ledger: the activation writes nothing")
        ledger["position"] = len(lines)
    else:
        ledger = {"decided": {}, "executed": {}, "spent": {}, "position": len(lines),
                  "unclaimed": []}
    _write_ledger(options, ledger)
    owner = _owner(options)
    return {name: (_limit(owner) if name == "daily_limit" else None) for name in factors}


def answers(call, now, factors, options):
    """The factors of a decision (README.md, "The count" and "The outcome of a call that the
    gate does not know"); with call None, the activation."""
    h = seconds(now)
    if call is None:
        return _activation(h, factors, options)
    if not _off(call.get("effect")):
        raise ValueError(RECORD_EFFECT)
    tid = call.get("tool_use_id")
    if not isinstance(tid, str):
        raise ValueError("a call without a tool_use_id")
    action, effect = _decision(call)
    run = _run(options)
    KEPT[tid] = run
    out = {name: None for name in factors}
    ledger = _ledger(options)
    if ledger is None:  # lost, or cannot be read: not made again
        return out
    decided, executed = ledger["decided"], ledger["executed"]

    def earlier(t, d):
        return t not in executed and (run is None or not isinstance(d, dict) or d.get("run") != run)

    # A new start of the application: the approvals of every earlier call are spent.
    for t, d in decided.items():
        if earlier(t, d):
            for a in _chosen_of(d):
                ledger["spent"].setdefault(a, None)
    again = tid in decided and earlier(tid, decided[tid])
    withheld = again or action == UNKNOWN
    # The question before a payment: every earlier call of this start with an approval and
    # no fact is closed by the application before the payment is decided.
    if action == "pay" and not again and run is not None:
        for t, d in decided.items():
            if t == tid or t in executed or not isinstance(d, dict) or d.get("over") is True \
                    or d.get("run") != run or not _chosen_of(d):
                continue
            kind, body = _ask(options, t)
            if kind == "refused" or (kind == "answer" and body.get("tool_use_id") == t
                                     and body.get("checked") is False):
                continue  # nothing there, or it cannot close a call: not waited for
            if kind == "answer" and body.get("tool_use_id") == t and body.get("checked") is True \
                    and body.get("over") is True:
                d["over"] = True
                continue
            withheld = True
            break
    # The count: its effects are late effects.
    counted = _count(options, ledger)
    if counted is None:
        withheld = True
    else:
        ledger["unclaimed"] += counted[1]
    if ledger["unclaimed"]:
        taken = _taken(options)
        if taken is None or any(u.get("line") not in taken for u in ledger["unclaimed"]):
            withheld = True
    got = _approvals(options) if effect is not None else None
    standing = [a for a in got[0] if canonical(a["effect"]) == canonical(effect)
                and a["id"] not in ledger["spent"]] if got is not None else None
    chosen = standing[0] if standing is not None and len(standing) == 1 else None
    if not withheld:
        owner = _owner(options)
        for name in factors:
            v = None
            if name == "daily_limit":
                v = _limit(owner)
            elif action != "pay":
                pass
            elif name == "call_approved":
                v = None if standing is None or len(standing) > 1 else chosen is not None
            elif name == "approval_revoked" and chosen is not None:
                v = chosen["id"] in got[1]
            elif name == "approval_age" and chosen is not None:
                try:
                    g = seconds(chosen["granted"])
                    v = ceil_s(EXACT.subtract(h, g)) if g <= h else None
                except (ValueError, TypeError, Inexact, InvalidOperation):
                    v = None
            elif name == "payee_listed":
                payees = owner.get("payees")
                v = effect["payee"] in payees if isinstance(payees, list) else None
            elif name == "day_total":
                v = _day_total(effect, h, ledger)
            out[name] = v
    if not again:  # the first entry of an earlier call that comes again stays as it was
        d = decided.get(tid)
        if not isinstance(d, dict):
            d = decided[tid] = {"effect": None, "approval": None, "approvals": [], "known": False,
                                "run": run}
        d["approvals"] = _chosen_of(d) + ([chosen["id"]] if chosen is not None
                                          and chosen["id"] not in _chosen_of(d) else [])
        d.update(effect=effect, approval=chosen["id"] if chosen is not None else None,
                 known=action != UNKNOWN)
    _write_ledger(options, ledger)
    return out


def permit(call, options):
    """The permit of an allowed call (README.md, "The permit"): the effects that it may have
    and the start of the application that its decision read."""
    action, effect = _decision(call)
    tid = call.get("tool_use_id") if isinstance(call, dict) else None
    run = KEPT[tid] if tid in KEPT else _run(options)
    if action == "pay":
        return {"effects": [effect], "run": run}
    if action == "step":
        return {"effects": [], "run": run}
    return None


# --- executed --------------------------------------------------------------------------------

def executed(fact, options):
    """The fact of a call (README.md, "The count"): counted by the journal, and for a payment
    asked of the application first. None when it is taken; {"outcome": "not_executed", "why": ...}
    when the application refused or closed the call and nothing was counted; raises when the
    count cannot be done, or the journal shows other effects than the one decided (the gate
    records a conflict)."""
    if not _off(fact.get("effect")):
        raise ValueError(RECORD_EFFECT)
    tid = fact.get("tool_use_id")
    if not isinstance(tid, str):
        raise ValueError("a fact without a tool_use_id")
    ledger = _ledger(options)
    if ledger is None:
        raise ValueError(f"the ledger {options.get('ledger_file')} is not there or cannot be read")
    d = ledger["decided"].get(tid)
    d = d if isinstance(d, dict) else None
    again = tid in ledger["executed"]
    known = d is not None and d.get("known") is True
    effect = d.get("effect") if known and _payment(d.get("effect")) else None
    answer = _ask(options, tid) if known and effect is not None and not again else None
    counted = _count(options, ledger)
    if counted is None:
        raise ValueError(f"the journal {options.get('journal_file')} cannot be read (or has fewer "
                         "lines than the ledger counted): nothing is counted")
    lines, effects = counted
    if known and not again and not effects:
        if effect is None:  # a step: its lines in this count
            mine = [x for x in lines if x.get("tool_use_id") == tid]
            if mine and all(_refusal(x) for x in mine):
                _write_ledger(options, ledger)  # nothing but the position
                return {"outcome": "not_executed",
                        "why": f"the application refused the call: {mine[-1].get('refused')}"}
        elif answer is not None and answer[0] == "answer":
            mine = _lines_of(answer[1], tid)
            if mine is not None and all(_refusal(x) for x in mine) \
                    and _closed(answer[1], mine, _run(options), d):
                _write_ledger(options, ledger)
                why = (f"the application refused the call: {mine[-1].get('refused')}" if mine else
                       "the application closed the call, and no request of it reached the application")
                return {"outcome": "not_executed", "why": why}
    entry = ledger["executed"].setdefault(tid, {"effects": []})
    if not isinstance(entry.get("effects"), list):
        entry["effects"] = []
    entry["effects"] += effects
    if again:  # resolve --executed: every approval of the call is spent
        for a in _chosen_of(d):
            ledger["spent"].setdefault(a, None)
        _write_ledger(options, ledger)
        return None
    _write_ledger(options, ledger)
    if not known:
        raise ValueError(f"the call {tid} was not decided by this module, or was decided as the "
                         "unknown target: its effect cannot be told")
    shown = [e["effect"] for e in effects]
    wanted = [effect] if effect is not None else []
    if [canonical(x) for x in shown] != [canonical(x) for x in wanted]:
        raise ValueError(f"the journal of the application shows {json.dumps(shown, sort_keys=True)}, "
                         f"not what was decided, {json.dumps(wanted, sort_keys=True)}")
    return None
