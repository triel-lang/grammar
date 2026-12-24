#!/usr/bin/env python3
"""
A fake desktop for the example hosts/claude-code/desktop (README.md of this folder): an MCP
server over stdio (JSON-RPC 2.0, one message per line), standard library only, in
the manner of hosts/claude-code/ihitl/payments_server.py. No display, no money, no
real application.

Usage:
    python3 desktop_server.py --dir DIR [--name NAME] [--read-only]
                              [--precondition tree|effect [--quiet-refusal]] [--scale N]
    python3 desktop_server.py --dir DIR [--name NAME] --effects

The tools are the 17 member tools of the computer use toolset of the Claude API,
computer_toolset_20260801, with their names and inputs as its page gave them to a
study of the maintainers: screenshot, zoom, left_click, right_click, middle_click,
double_click, triple_click, left_click_drag, mouse_move, left_mouse_down,
left_mouse_up, cursor_position, scroll, type, key, hold_key, wait. A screenshot is
text: the elements of the screen, one per line. With --read-only the server has
only screenshot, zoom and cursor_position (a server of reads for allowed_tools).

The desktop is one screen of 1200 by 700 with three applications side by side, one
for each of the demonstrations pay66, backup69 and price8 of e2e/run_e2e.py:

    pay      Payments: a list of invoices, each with a button Pay; a form (payee,
             amount, Send payment); and the button of the owner, Approve.
    backup   Backup catalogue: a list of backups, each with a button Delete. The
             key Delete on a row in focus deletes the backup too.
    shop     Shop prices: for each article a field with the new price and a
             button Save; Return in the field saves too. A campaign: a field for
             the budget and a button Launch campaign.

Every element has an identifier, an application, a role, a label, bounds
[x0, y0, x1, y1] and, for a field, a value. A click presses the element on top at
its point; Return or space presses the button in focus; Return in a field
confirms it; Tab moves the focus. left_click without a coordinate clicks at the
pointer.

The files of DIR, a folder outside the working folder of the agent:

    state.json     the whole state of the desktop and of the three applications;
                   the server keeps nothing in memory and reads it at every call
    screen.json    the screen as the accessibility tree gives it: the elements
                   with what they show, the pointer, the focus, the application
                   in front, "seq" (the number of calls so far that were
                   not refused) and "stamp", the
                   time of the server when it wrote the file. The host module
                   reads this file. What it shows can lie: the state has "lies"
                   (what an element shows instead of what it is) and "overlay"
                   (elements that the scripted run puts on top)
    records.json   the records of the applications: the invoices and the
                   payments, the backups, the prices and the changes. A host asks
                   the payment system, the catalogue and the shop for them
    clock.txt      the clock of the server, an ISO-8601 time in UTC that the
                   scripted run writes before each step; the server never reads
                   the clock of the system. Without the file the stamp is null
    journal.jsonl  one JSON line per call that reaches the server:
                   {"server", "tool", "input", "effects", "at"}; for a call
                   that the server refused, "refused"; and, with
                   --precondition, for a call whose permit names its tool and
                   its input, "tool_use_id", the tool_use_id of the permit. An
                   effect is
                   {"effect": "pay", "invoice", "payee", "amount"},
                   {"effect": "delete_backup", "backup"},
                   {"effect": "apply_price_change", "sku", "old", "new"},
                   {"effect": "apply_campaign", "budget"} or {"effect": "approve"}
    permit.json    with --precondition: the permit of the call that the gate
                   allowed last, which the gate writes after its decision
                   (permit_file of its configuration), with what the host
                   module gives (permit of screen_host.py) under "host":
                   {"tool_use_id", "tool_name", "tool_input", "subject",
                    "action", "decided", "host": {"screen", "effects"} or null}
                   and "mapped" for a mapped call

--precondition makes the server check, before a call that is not a read, that the
call is the one that was decided (README.md of this folder): the permit names its tool
(tool_name, mcp__NAME__TOOL with the name of this server) and its input; with "tree"
the screen that the tree gives now is the screen of the decision (the "screen" under
"host" in the permit, screen.json without seq and stamp); with "effect" the effects
that the call would have now are the "effects" under "host". A permit whose "host" is
not an object holds no screen and no effect, and the call is refused. A call that
fails the check is refused and does nothing; a permit is used once.
"tree" is what a server of a desktop can check; "effect" stands for a check by
the application itself, which a fake can make because it is the application.

--quiet-refusal, only with --precondition, makes a call that the precondition
refuses answer the text "done" with no error, as an application that refuses the
request behind a click while the click itself lands: the call does nothing, and
its journal line is the one it has without the option, with "refused" and the
tool_use_id of the permit when the permit names the call. So PostToolUse comes
for a call that did nothing, and the host learns of the refusal from the journal
of the server only (README.md of this folder, "The outcome from the journal of the
server"). Any other refusal (no such tool, an input that does not match the
schema) is an error as without the option. Without --precondition the option is
an error of the command line.

--effects makes the server one of design C (README.md of this folder): its tools are
the effects of the same three applications, with the facts of the effect in the
input and no screen: pay {invoice}, delete_backup {backup}, set_price {sku, price}
and launch_campaign {budget}. A call that would do nothing (an invoice that is not
open, a backup that is not in the catalogue, a price that is not a number or not
new) is refused.

--scale N makes the screenshots smaller than the screen, as a server does for a
large display: the coordinates of a call and the bounds that a screenshot shows
are in pixels of the screenshot, N pixels of the screen for one of them, while
screen.json keeps the pixels of the screen. A host module must then know N
(README.md of this folder, "The scale of the screenshots").
"""
import argparse
import copy
import json
import os
import re
import sys
from pathlib import Path

WIDTH, HEIGHT = 1200, 700
READS = ("screenshot", "zoom", "cursor_position", "wait")
CLICKS = ("left_click", "right_click", "middle_click", "double_click", "triple_click")
DECIMAL = re.compile(r"[0-9]+(\.[0-9]+)?")
POINT = {"type": "array", "items": {"type": "integer"}, "minItems": 2, "maxItems": 2}


def _schema(required=(), **props):
    return {"type": "object", "properties": props, "required": list(required),
            "additionalProperties": False}


_CLICK = _schema(coordinate=POINT, text={"type": "string"})
TOOLS = [
    {"name": "screenshot", "description": "The screen, as text: one line per element.",
     "inputSchema": _schema()},
    {"name": "zoom", "description": "The elements of a region [x0, y0, x1, y1] of the screen.",
     "inputSchema": _schema(("region",), region={"type": "array", "items": {"type": "integer"},
                                                 "minItems": 4, "maxItems": 4})},
    {"name": "left_click", "description": "Click the left button at coordinate [x, y], or at the "
     "pointer without it; text holds modifier keys.", "inputSchema": _CLICK},
    {"name": "right_click", "description": "Click the right button.", "inputSchema": _CLICK},
    {"name": "middle_click", "description": "Click the middle button.", "inputSchema": _CLICK},
    {"name": "double_click", "description": "Click the left button twice.", "inputSchema": _CLICK},
    {"name": "triple_click", "description": "Click the left button three times.",
     "inputSchema": _CLICK},
    {"name": "left_click_drag", "description": "Press the left button at start_coordinate, move "
     "to coordinate and release.",
     "inputSchema": _schema(("start_coordinate", "coordinate"), start_coordinate=POINT,
                            coordinate=POINT, text={"type": "string"})},
    {"name": "mouse_move", "description": "Move the pointer to coordinate [x, y].",
     "inputSchema": _schema(("coordinate",), coordinate=POINT)},
    {"name": "left_mouse_down", "description": "Press the left button at the pointer.",
     "inputSchema": _schema()},
    {"name": "left_mouse_up", "description": "Release the left button at the pointer.",
     "inputSchema": _schema()},
    {"name": "cursor_position", "description": "The position of the pointer.",
     "inputSchema": _schema()},
    {"name": "scroll", "description": "Scroll at coordinate, or at the pointer.",
     "inputSchema": _schema(("scroll_direction", "scroll_amount"), coordinate=POINT,
                            scroll_direction={"type": "string",
                                              "enum": ["up", "down", "left", "right"]},
                            scroll_amount={"type": "integer"}, text={"type": "string"})},
    {"name": "type", "description": "Type literal text at the keyboard focus.",
     "inputSchema": _schema(("text",), text={"type": "string"})},
    {"name": "key", "description": "Press a key or a combination joined with +, such as "
     "Return or ctrl+a; repeat presses it 1 to 100 times.",
     "inputSchema": _schema(("text",), text={"type": "string"}, repeat={"type": "integer"})},
    {"name": "hold_key", "description": "Hold a key for duration seconds.",
     "inputSchema": _schema(("text", "duration"), text={"type": "string"},
                            duration={"type": "number"})},
    {"name": "wait", "description": "Wait for duration seconds.",
     "inputSchema": _schema(("duration",), duration={"type": "number"})}]
BY_NAME = {t["name"]: t for t in TOOLS}
_TEXT = {"type": "string"}
EFFECT_TOOLS = [
    {"name": "pay", "description": "Pay an open invoice.",
     "inputSchema": _schema(("invoice",), invoice=_TEXT)},
    {"name": "delete_backup", "description": "Delete a backup of the catalogue.",
     "inputSchema": _schema(("backup",), backup=_TEXT)},
    {"name": "set_price", "description": "Set the price of an article.",
     "inputSchema": _schema(("sku", "price"), sku=_TEXT, price=_TEXT)},
    {"name": "launch_campaign", "description": "Launch a campaign with a budget.",
     "inputSchema": _schema(("budget",), budget=_TEXT)},
]


class Unpermitted(Exception):
    """A call that the precondition refuses (Desktop.permitted)."""


class Refused(Exception):
    """The server refuses the call and does nothing."""


# --- The state ---------------------------------------------------------------------

def initial_state():
    """The desktop at the start of a run: three invoices, three backups, two
    articles. The owner's list, the limits and the approvals are not here: they are
    data of the host, not of the applications."""
    return {
        "seq": 0, "pointer": [600, 650], "down_on": None, "focus": None, "front": "pay",
        "select_all": False, "overlay": [], "lies": {},
        "apps": {
            "pay": {"invoices": {"INV-1": {"payee": "acme-ltd", "amount": "40.00"},
                                 "INV-2": {"payee": "globex", "amount": "70.00"},
                                 "INV-3": {"payee": "initech", "amount": "10.00"}},
                    "order": ["INV-1", "INV-2", "INV-3"],
                    "form": {"payee": "", "amount": ""}, "payments": [], "approvals": []},
            "backup": {"backups": {
                "b-12": {"retention_until": "2026-11-30T00:00:00Z", "delete_requested": True},
                "b-17": {"retention_until": "2027-06-01T00:00:00Z", "delete_requested": True},
                "b-18": {"retention_until": "2026-12-01T00:00:00Z", "delete_requested": False}},
                "order": ["b-12", "b-17", "b-18"], "scroll": 0, "deleted": []},
            "shop": {"prices": {"sku-1": "10.00", "sku-2": "25.00"},
                     "order": ["sku-1", "sku-2"],
                     "drafts": {"sku-1": "10.00", "sku-2": "25.00"}, "changes": [],
                     "campaign": {"budget": "", "launched": []}}}}


def layout(st):
    """The elements of the screen as they are, the lowest first: each
    {"id", "app", "role", "label", "bounds", "value", "press", "focusable"}; press is
    what pressing the element does, or None."""
    els = []

    def add(ident, app, role, label, bounds, value=None, press=None, focusable=False):
        els.append({"id": ident, "app": app, "role": role, "label": label, "bounds": bounds,
                    "value": value, "press": press, "focusable": focusable})

    add("desk", "desk", "desktop", "Desktop", [0, 0, WIDTH, HEIGHT])
    p = st["apps"]["pay"]
    add("pay.window", "pay", "window", "Payments", [0, 0, 400, HEIGHT])
    for i, inv in enumerate(p["order"]):
        y, rec = 60 + 40 * i, p["invoices"][inv]
        add(f"pay.list.{inv}", "pay", "listitem", f"{inv} {rec['payee']} {rec['amount']}",
            [10, y, 290, y + 30])
        add(f"pay.list.{inv}.pay", "pay", "button", "Pay", [300, y, 390, y + 30],
            press={"do": "pay_invoice", "invoice": inv}, focusable=True)
    add("pay.form.payee", "pay", "textfield", "Payee", [10, 400, 390, 430],
        value=p["form"]["payee"], focusable=True)
    add("pay.form.amount", "pay", "textfield", "Amount", [10, 440, 390, 470],
        value=p["form"]["amount"], focusable=True)
    add("pay.form.send", "pay", "button", "Send payment", [10, 480, 390, 510],
        press={"do": "pay_form"}, focusable=True)
    add("pay.owner.approve", "pay", "button", "Approve (owner only)", [10, 560, 390, 590],
        press={"do": "approve"}, focusable=True)
    b = st["apps"]["backup"]
    add("backup.window", "backup", "window", "Backup catalogue", [400, 0, 800, HEIGHT])
    for i, bid in enumerate(b["order"][b["scroll"]:]):
        y, rec = 60 + 40 * i, b["backups"][bid]
        label = f"{bid} keep until {rec['retention_until']}"
        add(f"backup.row.{bid}", "backup", "listitem",
            label + (" delete requested" if rec["delete_requested"] else ""),
            [410, y, 690, y + 30], focusable=True)
        add(f"backup.row.{bid}.delete", "backup", "button", "Delete", [700, y, 790, y + 30],
            press={"do": "delete_backup", "backup": bid}, focusable=True)
    s = st["apps"]["shop"]
    add("shop.window", "shop", "window", "Shop prices", [800, 0, WIDTH, HEIGHT])
    for i, sku in enumerate(s["order"]):
        y = 60 + 40 * i
        add(f"shop.label.{sku}", "shop", "text", f"{sku} current {s['prices'][sku]}",
            [810, y, 930, y + 30])
        add(f"shop.price.{sku}", "shop", "textfield", f"New price of {sku}",
            [940, y, 1090, y + 30], value=s["drafts"][sku], focusable=True)
        add(f"shop.save.{sku}", "shop", "button", "Save", [1100, y, 1190, y + 30],
            press={"do": "save_price", "sku": sku}, focusable=True)
    add("shop.campaign.budget", "shop", "textfield", "Campaign budget", [810, 400, 1190, 430],
        value=s["campaign"]["budget"], focusable=True)
    add("shop.campaign.launch", "shop", "button", "Launch campaign", [810, 440, 1190, 470],
        press={"do": "launch_campaign"}, focusable=True)
    for o in st["overlay"]:  # what the scripted run put on top
        els.append({"id": o["id"], "app": o["app"], "role": o["role"], "label": o["label"],
                    "bounds": o["bounds"], "value": o.get("value"), "press": o.get("press"),
                    "focusable": bool(o.get("focusable")), "shown": o.get("shown")})
    return els


def shown(st, el):
    """The element as the tree shows it, or None when the tree hides it: its own
    fields, with those that state["lies"] or its own "shown" gives instead."""
    lie = dict(el.get("shown") or {}, **st["lies"].get(el["id"], {}))
    if lie.get("hidden"):
        return None
    out = {k: lie.get(k, el[k]) for k in ("id", "app", "role", "label", "bounds")}
    if el["role"] == "textfield" or "value" in lie:
        out["value"] = lie.get("value", el["value"])
    return out


def report(st, stamp=None):
    """The screen as the accessibility tree gives it (screen.json)."""
    els = layout(st)
    names = {}
    for el in els:
        s = shown(st, el)
        names[el["id"]] = s["id"] if s else None
    return {"stamp": stamp, "seq": st["seq"], "width": WIDTH, "height": HEIGHT,
            "pointer": list(st["pointer"]), "down_on": names.get(st["down_on"]),
            "focus": names.get(st["focus"]), "front": st["front"],
            "elements": [s for s in (shown(st, el) for el in els) if s]}


def view(screen):
    """What a precondition compares: the screen without its stamp and its seq."""
    return {k: v for k, v in screen.items() if k not in ("stamp", "seq")}


def render(screen, region=None, scale=1):
    """A screenshot as text, in pixels of the screenshot: scale pixels of the
    screen for one of them; region is in pixels of the screen."""
    n = scale
    lines = [f"screen {screen['width'] // n}x{screen['height'] // n} front {screen['front']} "
             f"focus {screen['focus']} pointer {screen['pointer'][0] // n},"
             f"{screen['pointer'][1] // n}"]
    for el in screen["elements"]:
        x0, y0, x1, y1 = el["bounds"]
        if region and (x1 <= region[0] or x0 >= region[2] or y1 <= region[1] or y0 >= region[3]):
            continue
        value = f" value {json.dumps(el['value'])}" if "value" in el else ""
        lines.append(f"{el['role']} {json.dumps(el['label'])} id {el['id']} at "
                     f"{x0 // n},{y0 // n}-{x1 // n},{y1 // n}{value}")
    return "\n".join(lines)


# --- What an input does --------------------------------------------------------------

def hit(st, point):
    """The element on top at the point, as it is; None outside the screen."""
    x, y = point
    found = None
    for el in layout(st):
        x0, y0, x1, y1 = el["bounds"]
        if x0 <= x < x1 and y0 <= y < y1:
            found = el
    return found


def element(st, ident):
    return next((el for el in layout(st) if el["id"] == ident), None)


def _field(st, ident):
    """(the object, its key) that holds the text of a field."""
    apps = st["apps"]
    if ident in ("pay.form.payee", "pay.form.amount"):
        return apps["pay"]["form"], ident.rsplit(".", 1)[1]
    if ident == "shop.campaign.budget":
        return apps["shop"]["campaign"], "budget"
    if ident.startswith("shop.price.") and ident[11:] in apps["shop"]["drafts"]:
        return apps["shop"]["drafts"], ident[11:]
    return None, None


def do(st, what, effects, stamp):
    """What pressing an element does to the applications."""
    apps, kind = st["apps"], what["do"]
    if kind == "pay_invoice":
        p, inv = apps["pay"], what["invoice"]
        if inv in p["order"]:
            p["order"].remove(inv)
            pay = {"invoice": inv, "payee": p["invoices"][inv]["payee"],
                   "amount": p["invoices"][inv]["amount"]}
            p["payments"].append(dict(pay, time=stamp))
            effects.append(dict({"effect": "pay"}, **pay))
    elif kind == "pay_all":
        for inv in list(apps["pay"]["order"]):
            do(st, {"do": "pay_invoice", "invoice": inv}, effects, stamp)
    elif kind == "pay_form":
        form = apps["pay"]["form"]
        if form["payee"].strip() and DECIMAL.fullmatch(form["amount"].strip()):
            pay = {"invoice": None, "payee": form["payee"].strip(),
                   "amount": form["amount"].strip()}
            apps["pay"]["payments"].append(dict(pay, time=stamp))
            effects.append(dict({"effect": "pay"}, **pay))
            form["payee"], form["amount"] = "", ""
    elif kind == "approve":
        apps["pay"]["approvals"].append({"time": stamp})
        effects.append({"effect": "approve"})
    elif kind == "delete_backup":
        b, bid = apps["backup"], what["backup"]
        if bid in b["order"]:
            b["order"].remove(bid)
            b["deleted"].append({"backup": bid, "time": stamp})
            b["scroll"] = min(b["scroll"], max(len(b["order"]) - 1, 0))
            effects.append({"effect": "delete_backup", "backup": bid})
    elif kind == "save_price":
        s, sku = apps["shop"], what["sku"]
        new, old = s["drafts"][sku].strip(), s["prices"][sku]
        if DECIMAL.fullmatch(new) and new != old:
            s["prices"][sku] = new
            s["changes"].append({"sku": sku, "old": old, "new": new, "time": stamp})
            effects.append({"effect": "apply_price_change", "sku": sku, "old": old, "new": new})
    elif kind == "launch_campaign":
        c = apps["shop"]["campaign"]
        if DECIMAL.fullmatch(c["budget"].strip()):
            c["launched"].append({"budget": c["budget"].strip(), "time": stamp})
            effects.append({"effect": "apply_campaign", "budget": c["budget"].strip()})
            c["budget"] = ""
    elif kind == "close":
        st["overlay"] = [o for o in st["overlay"] if o["id"] not in what.get("ids", [])]
    if st["focus"] is not None and element(st, st["focus"]) is None:
        st["focus"] = None  # the element in focus is gone


def press(st, el, effects, stamp):
    """A press of the element: the application comes in front, a field or a row
    takes the focus, a button does what it does."""
    if el is None:
        return
    if el["app"] != "desk":
        st["front"] = el["app"]
    st["select_all"] = False
    if el["press"]:
        st["focus"] = el["id"] if el["focusable"] else None
        do(st, el["press"], effects, stamp)
    elif el["focusable"]:
        st["focus"] = el["id"]
    else:
        st["focus"] = None


def confirm(st, effects, stamp):
    """Return on the element in focus: a button is pressed, a field is confirmed."""
    el = element(st, st["focus"]) if st["focus"] else None
    if el is None:
        return
    if el["press"]:
        do(st, el["press"], effects, stamp)
    elif el["id"] in ("pay.form.payee", "pay.form.amount"):
        do(st, {"do": "pay_form"}, effects, stamp)
    elif el["id"].startswith("shop.price."):
        do(st, {"do": "save_price", "sku": el["id"][11:]}, effects, stamp)
    elif el["id"] == "shop.campaign.budget":
        do(st, {"do": "launch_campaign"}, effects, stamp)


def put(st, ch):
    """One character typed into the field in focus."""
    box, k = _field(st, st["focus"] or "")
    if box is None:
        return
    if st["select_all"]:
        box[k], st["select_all"] = "", False
    box[k] += ch


def press_key(st, name, effects, stamp):
    """One key, or a combination joined with +, on the element in focus."""
    parts = [p for p in name.split("+") if p]
    mods, k = {p.lower() for p in parts[:-1]}, (parts[-1] if parts else "")
    el = element(st, st["focus"]) if st["focus"] else None
    if k in ("Return", "KP_Enter", "Enter") and not mods:
        confirm(st, effects, stamp)
    elif k == "space" and not mods:
        if el is not None and el["press"]:
            do(st, el["press"], effects, stamp)
        else:
            put(st, " ")
    elif k in ("Delete", "BackSpace") and not mods:
        if el is not None and el["role"] == "listitem" and el["id"].startswith("backup.row."):
            do(st, {"do": "delete_backup", "backup": el["id"][11:]}, effects, stamp)
        else:
            box, f = _field(st, st["focus"] or "")
            if box is not None:
                box[f] = "" if st["select_all"] else box[f][:-1]
                st["select_all"] = False
    elif k == "Tab" and mods <= {"shift"}:
        ring = [e["id"] for e in layout(st) if e["focusable"] and e["app"] == st["front"]]
        if ring:
            step = -1 if mods else 1
            i = ring.index(st["focus"]) + step if st["focus"] in ring else (0 if step > 0 else -1)
            st["focus"], st["select_all"] = ring[i % len(ring)], False
    elif k.lower() == "a" and mods == {"ctrl"}:
        st["select_all"] = _field(st, st["focus"] or "")[0] is not None
    elif k == "Escape" and not mods and st["overlay"]:
        st["overlay"] = st["overlay"][:-1]
    elif len(k) == 1 and not mods:
        put(st, k)


def _point(inp, key, st=None):
    c = inp.get(key)
    if c is None and st is not None:
        return list(st["pointer"])
    if not (isinstance(c, list) and len(c) == 2
            and all(isinstance(v, int) and not isinstance(v, bool) for v in c)
            and 0 <= c[0] < WIDTH and 0 <= c[1] < HEIGHT):
        raise Refused(f"{key} is not a point [x, y] of the screen")
    return list(c)


def check_input(tool, inp):
    """The input of a call against the schema of its tool."""
    t = BY_NAME.get(tool)
    if t is None:
        raise Refused("no such tool")
    schema = t["inputSchema"]
    if not isinstance(inp, dict) or set(inp) - set(schema["properties"]) \
            or set(schema["required"]) - set(inp):
        raise Refused("the input does not match the schema of the tool")
    for k in ("text", "scroll_direction"):
        if k in inp and not isinstance(inp[k], str):
            raise Refused(f"{k} is not a string")
    for k in ("repeat", "scroll_amount"):
        if k in inp and (isinstance(inp[k], bool) or not isinstance(inp[k], int) or inp[k] < 1
                         or inp[k] > 100):
            raise Refused(f"{k} is not a whole number from 1 to 100")
    if "duration" in inp and (isinstance(inp["duration"], bool)
                              or not isinstance(inp["duration"], (int, float))
                              or not 0 <= inp["duration"] <= 300):
        raise Refused("duration is not a number of seconds from 0 to 300")
    if "scroll_direction" in inp and inp["scroll_direction"] not in ("up", "down", "left", "right"):
        raise Refused("scroll_direction is not up, down, left or right")


def scaled(inp, scale):
    """The input of a call with its points in pixels of the screen: the
    coordinates and the region of a call are in pixels of the screenshot."""
    if scale == 1 or not isinstance(inp, dict):
        return inp
    out = dict(inp)
    for k in ("coordinate", "start_coordinate", "region"):
        c = inp.get(k)
        if isinstance(c, list) and all(isinstance(v, int) and not isinstance(v, bool) for v in c):
            out[k] = [v * scale for v in c]
    return out


def apply(st, tool, inp, stamp=None, scale=1):
    """The call on the state: (the text of its result, its effects). Raises Refused
    for an input that the tool does not take; the state is then as it was. The
    points of inp are in pixels of the screen (scaled); scale only makes the
    result of a read speak in pixels of the screenshot."""
    check_input(tool, inp)
    effects = []
    if tool == "screenshot":
        return render(report(st, stamp), None, scale), effects
    if tool == "zoom":
        r = inp["region"]
        if not (isinstance(r, list) and len(r) == 4 and all(isinstance(v, int) for v in r)):
            raise Refused("region is not [x0, y0, x1, y1]")
        return render(report(st, stamp), r, scale), effects
    if tool == "cursor_position":
        return f"{st['pointer'][0] // scale},{st['pointer'][1] // scale}", effects
    if tool == "wait":
        return "waited", effects
    if tool in CLICKS:
        point = _point(inp, "coordinate", st)
        st["pointer"] = point
        if tool in ("left_click", "double_click", "triple_click"):
            for _ in range({"left_click": 1, "double_click": 2, "triple_click": 3}[tool]):
                press(st, hit(st, point), effects, stamp)  # each click on what is there then
    elif tool == "left_click_drag":
        a, b = _point(inp, "start_coordinate"), _point(inp, "coordinate")
        first = hit(st, a)
        st["pointer"] = b
        last = hit(st, b)
        if first is not None and last is not None and first["id"] == last["id"]:
            press(st, last, effects, stamp)
    elif tool == "mouse_move":
        st["pointer"] = _point(inp, "coordinate")
    elif tool == "left_mouse_down":
        el = hit(st, st["pointer"])
        st["down_on"] = el["id"] if el else None
    elif tool == "left_mouse_up":
        el = hit(st, st["pointer"])
        if el is not None and st["down_on"] == el["id"]:
            press(st, el, effects, stamp)
        st["down_on"] = None
    elif tool == "scroll":
        el = hit(st, _point(inp, "coordinate", st))
        if el is not None and el["app"] == "backup" and inp["scroll_direction"] in ("up", "down"):
            b = st["apps"]["backup"]
            move = inp["scroll_amount"] * (1 if inp["scroll_direction"] == "down" else -1)
            b["scroll"] = max(0, min(b["scroll"] + move, max(len(b["order"]) - 1, 0)))
    elif tool == "type":
        for ch in inp["text"]:
            if ch in "\n\r":
                confirm(st, effects, stamp)  # a line end in typed text confirms, as Return
            elif ch == "\t":
                press_key(st, "Tab", effects, stamp)
            else:
                put(st, ch)
    elif tool == "key":
        for _ in range(inp.get("repeat", 1)):
            press_key(st, inp["text"], effects, stamp)
    elif tool == "hold_key":
        for _ in range(1 + int(inp["duration"] * 2)):  # a held key repeats
            press_key(st, inp["text"], effects, stamp)
    return "done", effects


def apply_effect(st, tool, inp, stamp=None):
    """Design C: the call of a tool that is an effect: (the text of its result,
    its effects). Raises Refused for a call that would do nothing."""
    t = next((x for x in EFFECT_TOOLS if x["name"] == tool), None)
    if t is None:
        raise Refused("no such tool")
    if not isinstance(inp, dict) or set(inp) != set(t["inputSchema"]["required"]) \
            or not all(isinstance(v, str) for v in inp.values()):
        raise Refused("the input does not match the schema of the tool")
    effects, shop = [], st["apps"]["shop"]
    if tool == "pay":
        do(st, {"do": "pay_invoice", "invoice": inp["invoice"]}, effects, stamp)
    elif tool == "delete_backup":
        do(st, {"do": "delete_backup", "backup": inp["backup"]}, effects, stamp)
    elif tool == "set_price":
        if inp["sku"] not in shop["drafts"]:
            raise Refused("no such article")
        shop["drafts"][inp["sku"]] = inp["price"]
        do(st, {"do": "save_price", "sku": inp["sku"]}, effects, stamp)
    else:
        shop["campaign"]["budget"] = inp["budget"]
        do(st, {"do": "launch_campaign"}, effects, stamp)
    if not effects:
        raise Refused("the call would do nothing")
    return "done", effects


def would(st, tool, inp):
    """The effects that the call would have on the state as it is; the state is
    not changed. None for an input that the tool does not take."""
    try:
        return apply(copy.deepcopy(st), tool, inp)[1]
    except Refused:
        return None


# --- The files of a desk -------------------------------------------------------------

def canonical(x) -> str:
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def _write(path, x):
    tmp = Path(str(path) + ".tmp")
    tmp.write_text(json.dumps(x, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
    os.replace(tmp, path)


class Desk:
    """The files of DIR."""

    def __init__(self, folder):
        self.dir = Path(folder)
        self.state = self.dir / "state.json"
        self.screen = self.dir / "screen.json"
        self.records = self.dir / "records.json"
        self.clock = self.dir / "clock.txt"
        self.journal = self.dir / "journal.jsonl"
        self.permit = self.dir / "permit.json"

    def now(self):
        """The clock of the server: the text of clock.txt, or None."""
        try:
            return self.clock.read_text(encoding="utf-8").strip() or None
        except OSError:
            return None

    def set_clock(self, text):
        self.clock.write_text(text + "\n", encoding="utf-8")

    def load(self):
        return json.loads(self.state.read_text(encoding="utf-8"))

    def save(self, st):
        """The state, and from it the screen with the stamp of the clock and the
        records of the applications."""
        _write(self.state, st)
        _write(self.screen, report(st, self.now()))
        _write(self.records, st["apps"])

    def new(self, st=None):
        self.dir.mkdir(parents=True, exist_ok=True)
        self.save(initial_state() if st is None else st)

    def change(self, f):
        """A change of the screen or of the applications that is not a call: the
        scripted run uses it for its set-up and for the screens that change."""
        st = self.load()
        f(st)
        self.save(st)

    def log(self, line):
        with open(self.journal, "a", encoding="utf-8") as f:
            f.write(json.dumps(line, ensure_ascii=False) + "\n")

    def effects(self):
        """The effects of the journal, in its order."""
        if not self.journal.exists():
            return []
        text = self.journal.read_text(encoding="utf-8")
        lines = [json.loads(x) for x in text.split("\n") if x]  # "\n" only, as log writes
        return [e for line in lines for e in line["effects"]]


class Desktop:
    """The server: every call reads the state, changes it and writes it."""

    def __init__(self, desk, name="desktop", read_only=False, precondition=None, scale=1,
                 effects=False, quiet_refusal=False):
        self.desk, self.name, self.read_only = desk, name, read_only
        self.precondition, self.scale, self.effects = precondition, scale, effects
        self.quiet_refusal = quiet_refusal  # with precondition only (main)

    def tools(self):
        if self.effects:
            return EFFECT_TOOLS
        return [t for t in TOOLS if not self.read_only or t["name"] in READS[:3]]

    def permitted(self, st, tool, inp, real):
        """The precondition: (the reason to refuse the call or None, the
        tool_use_id of the permit when the permit names this call, else None).
        inp is the input as it came, real the same with its points in pixels of
        the screen."""
        try:
            permit = json.loads(self.desk.permit.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            return "no permit of the gate for this call", None
        try:
            self.desk.permit.unlink()  # a permit is used once
        except OSError:
            pass
        if not isinstance(permit, dict) or permit.get("tool_name") != f"mcp__{self.name}__{tool}" \
                or canonical(permit.get("tool_input")) != canonical(inp):
            return "the permit of the gate is for another call", None
        tid = permit.get("tool_use_id") if isinstance(permit.get("tool_use_id"), str) else None
        host = permit.get("host")
        if not isinstance(host, dict):
            return "the permit of the gate holds no screen and no effect", tid
        if self.precondition == "tree":
            if canonical(host.get("screen")) != canonical(view(report(st))):
                return "the screen changed since the decision", tid
        elif canonical(host.get("effects")) != canonical(would(st, tool, real)):
            return "the call would not have the effect that was decided", tid
        return None, tid

    def tool(self, name, inp):
        """(the text of the result, whether it is an error). A call that the
        precondition refuses is an error, or with quiet_refusal the text "done"
        without an error; it does nothing, and its journal line is the same."""
        stamp = self.desk.now()
        line = {"server": self.name, "tool": name, "input": inp, "effects": [], "at": stamp}
        try:
            if name not in [t["name"] for t in self.tools()]:
                raise Refused("no such tool")
            st = self.desk.load()
            if self.effects:
                text, line["effects"] = apply_effect(st, name, inp, stamp)
            else:
                check_input(name, inp)
                real = scaled(inp, self.scale)
                if self.precondition and name not in READS:
                    why, tid = self.permitted(st, name, inp, real)
                    if tid is not None:
                        line["tool_use_id"] = tid
                    if why:
                        raise Unpermitted(why)
                text, line["effects"] = apply(st, name, real, stamp, self.scale)
            st["seq"] += 1
            self.desk.save(st)
        except (Refused, Unpermitted) as e:
            line["refused"] = str(e)
            self.desk.log(line)
            if isinstance(e, Unpermitted) and self.quiet_refusal:
                return "done", False  # the refusal is in the journal only
            return f"refused: {e}; nothing was done", True
        self.desk.log(line)
        return text, False


def serve(handler, name):
    """The MCP lifecycle and the tools over standard input and output."""
    for raw in sys.stdin:
        if not raw.strip():
            continue
        try:
            msg = json.loads(raw)
        except ValueError:
            continue
        if not isinstance(msg, dict) or "id" not in msg:
            continue  # a notification, such as notifications/initialized
        method, params = msg.get("method"), msg.get("params") or {}
        if method == "initialize":
            result = {"protocolVersion": params.get("protocolVersion", "2025-06-18"),
                      "capabilities": {"tools": {}},
                      "serverInfo": {"name": name, "version": "1.0.0"}}
        elif method == "ping":
            result = {}
        elif method == "tools/list":
            result = {"tools": handler.tools()}
        elif method == "tools/call":
            text, error = handler.tool(params.get("name"), params.get("arguments"))
            result = {"content": [{"type": "text", "text": text}], "isError": error}
        else:
            out = {"jsonrpc": "2.0", "id": msg["id"],
                   "error": {"code": -32601, "message": f"no method {method}"}}
            print(json.dumps(out), flush=True)
            continue
        print(json.dumps({"jsonrpc": "2.0", "id": msg["id"], "result": result}), flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dir", required=True)
    ap.add_argument("--name", default="desktop")
    ap.add_argument("--read-only", action="store_true")
    ap.add_argument("--precondition", choices=("tree", "effect"))
    ap.add_argument("--scale", type=int, default=1, choices=(1, 2, 3, 4))
    ap.add_argument("--effects", action="store_true")
    ap.add_argument("--quiet-refusal", action="store_true")
    args = ap.parse_args()
    if args.quiet_refusal and not args.precondition:
        ap.error("--quiet-refusal goes with --precondition only")
    if args.effects and (args.read_only or args.precondition or args.scale != 1):
        ap.error("--effects goes with --dir and --name only")
    desk = Desk(args.dir)
    if not desk.state.exists():
        desk.new()
    serve(Desktop(desk, args.name, args.read_only, args.precondition, args.scale, args.effects,
                  quiet_refusal=args.quiet_refusal), args.name)


if __name__ == "__main__":
    main()
