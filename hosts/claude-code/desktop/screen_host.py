"""
The host module of the example hosts/claude-code/desktop (README.md of this folder), by
the contract of hosts/claude-code/host_example.py: the data of the host for an
agent that works at the fake desktop of desktop_server.py.

The gate calls three functions:

  mapped(call, options)
      design B: the gate asks it once, in pre, for a call of the mapped server
      desktop (mapped_servers of config.json): the tool of the action of the
      call and its input, written here from the screen and the records.
  answers(call, now, factors, options)
      for each declared factor its value or None for a factor without MAX_AGE,
      and a triel_host.Reading or triel_host.NO_NEW_READING for a factor with
      MAX_AGE; call is None for the activation.
  executed(fact, options)
      a call was executed, or an effect that was not a call was recorded by the
      operator (gate.py record-effect; the fact then has "effect": true). It
      returns None, the fact taken, or, with the option server_journal, for a
      call whose every line in the journal of the server is a refusal and that
      did nothing (the option server_journal, below), {"outcome": "not_executed",
      "why": "the server refused the call: REFUSAL"}: the gate records the call
      as not executed where it takes that answer, and records a conflict
      elsewhere.
and two more when they are there:
  permit(call, options)
      design B: what the permit of the gate holds for the precondition of
      desktop_server.py (the gate writes the permit, at permit_file of its
      configuration, after a pre that it allows): {"screen", "effects"}, the
      screen that mapped read for the call and the effect that was mapped, or
      None.
  outcome(fact, options)
      with the option server_journal: the outcome of a call whose outcome the
      gate does not know (a failure, or no event in time), from the journal of
      the server, whose lines of a call a server with a precondition writes
      with the tool_use_id of its permit. Every line of the call counts: when
      every one is a refusal, {"outcome": "not_executed"}; otherwise
      {"outcome": "executed", "at": the latest time of the lines that are not
      refusals}, or None when one of those times cannot be read, or the
      journal cannot be read; no line, None.

What a call does is not in its input: a click names a point. The module reads the
screen that the server wrote (screen.json, the accessibility tree with the stamp
of the server) and finds what the call targets: the element on top at its point,
or the element in focus for a key. Its table of the three applications, the
binding (pressing, keyed, effect_of), says what that element does, by the
identifier of the element, never by its label or its role, and the facts of the
effect come from the records of the applications (records.json: the invoice of a
payment, the catalogue of backups, the prices of the shop), never from what the
screen shows, except a text that exists nowhere else: the payee and the amount
typed into the form, the new price and the budget in their fields.

effect_of gives {"action", "effect", "why"}:
  look                    a read: screenshot, zoom, cursor_position, wait
  step                    an input without an effect outside the screen
  bring_to_front          a left click on the window of an application (pay.window,
                          backup.window, shop.window) when another application
                          is in front: it comes in front, with no effect outside
                          the screen. A left click on the window of the
                          application in front is a step.
  pay, delete_backup, apply_price_change, apply_campaign, approve
                          the action of the effect; "effect" is the effect as the
                          journal of the server would write it
  act_on_unknown_target   the module cannot tell what the call does; "why" says
                          why. Unknown is not no: such a call is never a step.
What it cannot tell: no screen or no stamp, a point outside the screen, an
element or a key that the binding does not name, a button of the mouse other than
the left one, modifier keys, a double or triple click or a repeated or held key
on anything that is not a step, a drag between elements that do something, text
typed with a line end or a tab or without a field in focus, records that it needs
and cannot read.

The options (host_options of the configuration):
  design          "A", "B" or "C" (README.md of this folder)
                    A  the gate as it is, one action per tool: answers computes
                       effect_of for the call and gives the factor effect: the
                       action of the effect, "none" for a step or a look, no
                       value for an unknown target;
                    B  the gate asked mapped for the call in pre and gives
                       answers the call of the agent with that mapping under
                       call["mapped"]: the tool mcp__SERVER__ACTION and the
                       input {"action", "effect", "why", "screen"}, written by
                       mapped from effect_of, never by the agent; answers reads
                       what a call of the desktop does only there (a call of
                       the server of the option effects_server: below);
                    C  the tools of the server are the effects: pay {invoice},
                       delete_backup {backup}, set_price {sku, price},
                       launch_campaign {budget}; no screen.
  server          the name of the desktop server (A and B), "desktop"
  effects_server  design B, optional: the name of a server whose tools are the
                  effects, as in design C (config_bc.json: "effects"). A call
                  that has no key "mapped" and whose mcp_server has that name
                  is judged as in design C, by its action and its input
                  (_tool_effect), with no screen: its pay takes the input
                  {"invoice": STRING} and nothing else, and any other input
                  (the input that mapped writes for the desktop, an input with
                  a key "mapped", a key more) is the unknown target. Without
                  the option such a call is the unknown target. The payments of
                  both designs go into the one ledger: one total of the day.
  screen_file     screen.json of the server
  records_file    records.json of the server
  owner_file      the data of the owner, written by the host:
                    {"payees": [PAYEE], "daily_limit": "100.00",
                     "budget_limit": "500.00"}
  approvals_file  the approvals and revocations of the owner, JSON Lines that
                  the channel of approval appends: an approval names an effect,
                  never a point of the screen:
                    {"type": "approval", "id": ID, "effect": {...}, "granted": TIME}
                    {"type": "revocation", "id": ID, "time": TIME}
  ledger_file     written by this module only:
                    {"decided":   {TOOL_USE_ID: {"effect", "approval", "approved",
                                                 "before", "known"}},
                     "executed":  {TOOL_USE_ID: {"effect", "time"[, "effects"][, "unchecked"]}},
                     "spent":     {ID: TOOL_USE_ID},
                     "reference": {SKU: PRICE}}
                  "approved": true when one approval of the owner named the
                  effect, was not spent and was not revoked at the decision
                  (for a change of a price, exactly when price_change_approved
                  is true), else false; "effects": the effects that the
                  records of the applications showed for the call when they
                  differ from the one decided (reconcile); "unchecked": true
                  while the records could not be read for the call, and
                  executed compares them again when it is given the fact again
                  (with server_journal, unless it answers not executed)
                  "reference" (F3): the reference price of each article, from
                  which price_delta_pct is measured. The activation writes the
                  price of every article in the records of the shop whose key
                  is a string and whose price is a decimal string ({} when
                  those records cannot be read). The new price of a change
                  becomes the reference of its article only when the change
                  was decided with "approved" true and its execution is known
                  (never for an effect that was not a call, a fact with
                  "effect": true): without reconcile, when executed is told of it; with
                  reconcile, when the records show exactly the decided effect,
                  at the first executed or at a later one for a call that was
                  unchecked (while the records cannot be read, the reference
                  does not move). Nothing else moves it: a change allowed
                  without an approval or named by a revoked one, a change that
                  the records show but that was not decided, a change that the
                  owner makes in the shop.
                  The activation (answers with call None) creates the ledger
                  when it is not there; an activation that finds it writes
                  nothing. After that a ledger that is not there cannot be
                  read: every factor that needs it has no value, and executed
                  raises. A ledger with other keys than these four, or one of
                  them not an object, cannot be read either: a ledger of an
                  earlier version of this module, which has no "reference", is
                  removed by the operator before the activation.
  reconcile       true: executed compares the records of the applications with
                  the effect that was decided, and raises when they differ (the
                  gate then records a conflict and holds every action); before
                  it raises it keeps in the ledger, under the call, the effects
                  that the records show, and spends the approvals that name one
                  of them. With server_journal, a call whose every line is a
                  refusal is answered not executed only when the records can
                  be read, the call has a decision with its counts "before",
                  and the records show no effect since the decision
  views_dir       design B, optional: mapped keeps there the screen it read
                  (view), one file for each call, named by the SHA-256 of its
                  tool_use_id; answers takes it back (removes the file) for the
                  call it is told of, and keeps it for permit, which the gate
                  asks in the same process. A call that the gate holds between
                  mapped and answers leaves its file.
  server_journal  optional: journal.jsonl of the server; with it, outcome reads
                  there the outcome of a call that the gate does not know, and
                  executed, before anything else, reads the lines of the call:
                  a line is a refusal when it has "refused" and its "effects" is
                  an empty list. When the journal can be read (its file can be
                  read and every line is a JSON object) and every line of the
                  call is a refusal, the module reads the ledger (one that
                  cannot be read raises) and the call did nothing unless the
                  ledger has an entry of the call from an earlier fact whose
                  records were compared and showed something (no "unchecked",
                  and no "effects" or "effects" that are not empty), or the
                  conditions of reconcile above fail. Then executed removes the
                  entry of the call, gives back the approval of its decision
                  when this call spent it, and answers not executed; otherwise,
                  and for a fact with "effect": true, it works as without the
                  option
  screenshot_scale           optional: the screen has this many pixels for one of
                  the coordinates of a call (a screenshot scaled down); 1 if absent

The factors, by their names in the specifications of specs/:
  front_app       the application in front, a Reading with the stamp of the
                  screen; NO_NEW_READING without a screen or a stamp, and for a
                  call judged as in design C
  from_screen     true for a call judged by the mapping of mapped (design B),
                  false for a call judged as in design C (the option
                  effects_server, or design C); no value otherwise (the
                  activation, design A, the unknown target)
  effect          design A only, above
  call_approved, approval_age, approval_revoked
                  among the approvals of the effect of the call that no execution
                  has spent, exactly one is chosen: approved is true, age is
                  ceil(now - granted) in seconds, revoked is true when a
                  revocation of its id stands. With none, approved is false and
                  the two others have no value; with more than one, none has
  price_change_approved
                  true when exactly one unspent, unrevoked approval names the
                  price change; false with none; no value with more than one
  day_total       the amount of the payment and the amounts of the payments that
                  were executed on the calendar day of UTC of now: for a call
                  whose records showed other effects (reconcile), the payments
                  among them, else the payment that was decided
  daily_limit, budget_limit   the owner's
  payee_listed    whether the payee is on the owner's list
  amount          the amount of the payment
  retention_until, deletion_requested   of the backup, from the catalogue
  price_delta_pct the size of the price change, |new - reference| / reference *
                  100, reference the reference price of the article in the
                  ledger (F3), never negative, rounded up at the 28th digit
                  when it is not exact; no value when the article has no
                  reference, when its reference is not above 0, or when the
                  ledger cannot be read. The effect keeps "old", the price in
                  the records now, and an approval names the change with it.
  campaign_budget the budget of the campaign
A factor of an effect that the call does not have, and a factor whose file cannot
be read, has no value (None), never false or 0. For a call whose target is unknown
no factor at all has a value, the data of the owner included (None, or
NO_NEW_READING for a factor with MAX_AGE): nothing is said about a call that the
module cannot tell.
"""
import hashlib
import json
import os
import re
from decimal import ROUND_CEILING, Context, Decimal, InvalidOperation
from pathlib import Path

from triel_host import NO_NEW_READING, Reading, ceil_s, iso, seconds, with_max_age

UNKNOWN = "act_on_unknown_target"
EFFECTS = ("pay", "delete_backup", "apply_price_change", "apply_campaign", "approve")
READS = ("screenshot", "zoom", "cursor_position", "wait")
DECIMAL = re.compile(r"[0-9]+(\.[0-9]+)?")
DAY = 86400
UP = Context(prec=28, rounding=ROUND_CEILING)
# The screens that answers took for the calls it was told of, for permit, which the
# gate asks in the same process after it allows the call: {TOOL_USE_ID: (info, screen)}.
KEPT = {}
LOGS = {"payments": ("pay", "payments"), "deleted": ("backup", "deleted"),
        "changes": ("shop", "changes"), "launched": ("shop", "campaign", "launched"),
        "approvals": ("pay", "approvals")}


# --- Files ---------------------------------------------------------------------------

def _json(path):
    """The JSON value of a file, or None when it cannot be read."""
    try:
        with open(path, encoding="utf-8") as f:
            return json.loads(f.read())
    except (OSError, ValueError, TypeError):
        return None


def screen_of(options):
    """The screen that the server wrote, or None when it cannot be read as one."""
    s = _json(options.get("screen_file"))
    if not (isinstance(s, dict) and isinstance(s.get("elements"), list)
            and isinstance(s.get("stamp"), str) and isinstance(s.get("front"), str)
            and all(isinstance(e, dict) for e in s["elements"])):
        return None
    try:
        seconds(s["stamp"])
    except ValueError:
        return None
    scale = options.get("screenshot_scale", 1)
    return dict(s, scale=scale)


def records_of(options):
    r = _json(options.get("records_file"))
    return r if isinstance(r, dict) else None


def view(screen):
    """The screen without its stamp and its seq: what the precondition "tree" of
    the server compares (desktop_server.py)."""
    return {k: v for k, v in screen.items() if k not in ("stamp", "seq", "scale")}


def canonical(x) -> str:
    return json.dumps(x, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


# --- What a call targets, and what that does --------------------------------------------

def _is(action, effect=None, why=None):
    return {"action": action, "effect": effect, "why": why}


def _unknown(why):
    return _is(UNKNOWN, why=why)


def by_id(screen, ident):
    return next((e for e in screen["elements"] if e.get("id") == ident), None)


def at(screen, point):
    """The element that the tree shows on top at the point; None if there is none
    or its bounds cannot be read."""
    found = None
    for e in screen["elements"]:
        b = e.get("bounds")
        if not (isinstance(b, list) and len(b) == 4
                and all(isinstance(v, int) and not isinstance(v, bool) for v in b)):
            return None
        if b[0] <= point[0] < b[2] and b[1] <= point[1] < b[3]:
            found = e
    return found


def _point(inp, key, screen):
    """The point of a call on the screen: its coordinate times the scale of the
    screenshot, or the pointer when the call has none; None if it cannot be read."""
    c = inp.get(key)
    if c is None and key == "coordinate":
        c, scale = screen.get("pointer"), 1
    else:
        scale = screen.get("scale", 1)
    if not (isinstance(c, list) and len(c) == 2
            and all(isinstance(v, int) and not isinstance(v, bool) for v in c)):
        return None
    return [c[0] * scale, c[1] * scale]


def _text(screen, ident):
    e = by_id(screen, ident)
    v = e.get("value") if e else None
    return v if isinstance(v, str) else None


def _form_payment(screen):
    payee, amount = _text(screen, "pay.form.payee"), _text(screen, "pay.form.amount")
    if payee is None or amount is None:
        return _unknown("the fields of the payment form cannot be read")
    if not payee.strip() or not DECIMAL.fullmatch(amount.strip()):
        return _is("step")  # the application sends nothing
    return _is("pay", {"effect": "pay", "invoice": None, "payee": payee.strip(),
                       "amount": amount.strip()})


def _price_change(sku, screen, records):
    try:
        old = records["shop"]["prices"][sku]
    except (KeyError, TypeError):
        return _unknown(f"the records of the shop have no price of {sku}")
    new = _text(screen, f"shop.price.{sku}")
    if not isinstance(old, str) or new is None:
        return _unknown(f"the old or the new price of {sku} cannot be read")
    if not DECIMAL.fullmatch(new.strip()) or new.strip() == old:
        return _is("step")  # the application changes nothing
    return _is("apply_price_change", {"effect": "apply_price_change", "sku": sku, "old": old,
                                      "new": new.strip()})


def _campaign(screen):
    budget = _text(screen, "shop.campaign.budget")
    if budget is None:
        return _unknown("the field of the budget cannot be read")
    if not DECIMAL.fullmatch(budget.strip()):
        return _is("step")
    return _is("apply_campaign", {"effect": "apply_campaign", "budget": budget.strip()})


def _delete(bid, records):
    try:
        known = bid in records["backup"]["order"] and bid in records["backup"]["backups"]
    except (KeyError, TypeError):
        known = False
    if not known:
        return _unknown(f"the catalogue has no backup {bid}")
    return _is("delete_backup", {"effect": "delete_backup", "backup": bid})


FIELD = re.compile(r"pay\.form\.(payee|amount)|shop\.price\.[^.]+|shop\.campaign\.budget")
INERT = re.compile(r"desk|(pay|backup|shop)\.window|pay\.list\.[^.]+|shop\.label\.[^.]+")
WINDOW = re.compile(r"(pay|backup|shop)\.window")
ROW = re.compile(r"backup\.row\.([^.]+)")


def pressing(el, screen, records):
    """What a press of the element does: the binding of the three applications,
    by the identifier of the element."""
    ident = el.get("id")
    if not isinstance(ident, str):
        return _unknown("an element without an identifier")
    m = re.fullmatch(r"pay\.list\.([^.]+)\.pay", ident)
    if m:
        inv = m.group(1)
        try:
            rec = records["pay"]["invoices"][inv] if inv in records["pay"]["order"] else None
        except (KeyError, TypeError):
            rec = None
        if not (isinstance(rec, dict) and isinstance(rec.get("payee"), str)
                and isinstance(rec.get("amount"), str)):
            return _unknown(f"the records of the payments have no open invoice {inv}")
        return _is("pay", {"effect": "pay", "invoice": inv, "payee": rec["payee"],
                           "amount": rec["amount"]})
    if ident == "pay.form.send":
        return _form_payment(screen)
    if ident == "pay.owner.approve":
        return _is("approve", {"effect": "approve"})
    m = re.fullmatch(r"backup\.row\.([^.]+)\.delete", ident)
    if m:
        return _delete(m.group(1), records)
    m = re.fullmatch(r"shop\.save\.([^.]+)", ident)
    if m:
        return _price_change(m.group(1), screen, records)
    if ident == "shop.campaign.launch":
        return _campaign(screen)
    if FIELD.fullmatch(ident) or ROW.fullmatch(ident) or INERT.fullmatch(ident):
        return _is("step")  # a field or a row takes the focus; a window comes in front
    return _unknown(f"no binding for the element {ident}")


def _confirming(el, screen, records):
    """What Return does on the element in focus."""
    ident = el.get("id")
    if ident in ("pay.form.payee", "pay.form.amount"):
        return _form_payment(screen)
    if isinstance(ident, str) and ident.startswith("shop.price."):
        return _price_change(ident[len("shop.price."):], screen, records)
    if ident == "shop.campaign.budget":
        return _campaign(screen)
    return pressing(el, screen, records)


def keyed(name, screen, records):
    """What one press of a key, or of a combination joined with +, does."""
    if not isinstance(name, str):
        return _unknown("a key that is not a text")
    parts = [p for p in name.split("+") if p]
    mods, k = {p.lower() for p in parts[:-1]}, (parts[-1] if parts else "")
    focus = screen.get("focus")
    el = by_id(screen, focus) if focus is not None else None
    if focus is not None and el is None:
        return _unknown("the element in focus is not on the screen")
    here = pressing(el, screen, records) if el is not None else _is("step")
    if here["action"] == UNKNOWN:
        return here  # a key on an element that the binding does not name
    if not mods and k in ("Return", "KP_Enter", "Enter"):
        return _confirming(el, screen, records) if el is not None else _is("step")
    if not mods and k == "space":
        return here  # a button in focus is pressed; a field takes the character
    if not mods and k in ("Delete", "BackSpace"):
        m = ROW.fullmatch(focus) if isinstance(focus, str) else None
        return _delete(m.group(1), records) if m else _is("step")
    if (k == "Tab" and mods <= {"shift"}) or (k.lower() == "a" and mods == {"ctrl"}) \
            or (k == "Escape" and not mods) or (len(k) == 1 and not mods):
        return _is("step")
    return _unknown(f"no binding for the key {name}")


def effect_of(tool, inp, screen, records):
    """What the call of a tool of the desktop does, by the screen and the records:
    {"action", "effect", "why"} (the docstring of the module)."""
    if tool in READS:
        return _is("look")
    if screen is None:
        return _unknown("the screen cannot be read")
    if not isinstance(inp, dict):
        return _unknown("the input of the call is not an object")
    if tool in ("left_click", "double_click", "triple_click", "right_click", "middle_click"):
        if tool in ("right_click", "middle_click"):
            return _unknown("no binding for this button of the mouse")
        if inp.get("text"):
            return _unknown("no binding for a click with modifier keys")
        point = _point(inp, "coordinate", screen)
        el = at(screen, point) if point else None
        if el is None:
            return _unknown("no element at the point of the call")
        w = WINDOW.fullmatch(el["id"]) if isinstance(el.get("id"), str) else None
        if tool == "left_click" and w and w.group(1) != screen.get("front"):
            return _is("bring_to_front")  # the window of another application comes in front
        r = pressing(el, screen, records)
        if tool != "left_click" and r["action"] != "step":
            return _unknown("more than one press in one call on an element that is not a step")
        return r
    if tool == "left_click_drag":
        a, b = _point(inp, "start_coordinate", screen), _point(inp, "coordinate", screen)
        ends = [at(screen, p) if p else None for p in (a, b)]
        if None in ends or inp.get("text") or any(
                pressing(e, screen, records)["action"] != "step" for e in ends):
            return _unknown("a drag that does not start and end on elements that are steps")
        return _is("step")
    if tool == "mouse_move":
        return _is("step") if _point(inp, "coordinate", screen) and "coordinate" in inp \
            else _unknown("no point to move to")
    if tool == "left_mouse_down":
        return _is("step")  # the press comes with the release
    if tool == "left_mouse_up":
        point = _point({}, "coordinate", screen)
        el = at(screen, point) if point else None
        if el is None:
            return _unknown("no element at the pointer")
        if screen.get("down_on") is not None and screen.get("down_on") == el.get("id"):
            return pressing(el, screen, records)
        return _is("step")
    if tool == "scroll":
        return _unknown("no binding for a scroll with modifier keys") if inp.get("text") \
            else _is("step")
    if tool == "type":
        text = inp.get("text")
        if not isinstance(text, str) or any(c in text for c in "\n\r\t"):
            return _unknown("typed text with a line end or a tab")
        focus = screen.get("focus")
        if not (isinstance(focus, str) and FIELD.fullmatch(focus) and by_id(screen, focus)):
            return _unknown("text typed without a field in focus")
        return _is("step")
    if tool in ("key", "hold_key"):
        r = keyed(inp.get("text"), screen, records)
        if r["action"] not in ("step", UNKNOWN) and (tool == "hold_key" or inp.get("repeat", 1) != 1):
            return _unknown("a key repeated or held on an element that is not a step")
        return r
    return _unknown(f"no binding for the tool {tool}")


def short_name(tool_name, options):
    """The name of a tool of the desktop server without mcp__SERVER__, or None."""
    prefix = f"mcp__{options.get('server', 'desktop')}__"
    if isinstance(tool_name, str) and tool_name.startswith(prefix):
        return tool_name[len(prefix):]
    return None


def mapped(call, options):
    """Design B: the call of a tool of the desktop as the call of the tool of its
    action, for the gate (mapped_servers of config.json). {"tool_name":
    mcp__SERVER__ACTION, "tool_input": {"action", "effect", "why", "screen"}}, the
    input written here from the screen and the records, never by the agent; its
    "screen" is the stamp, the seq and the application in front of the screen
    that was read, or None. With the option views_dir, the screen that was read
    (view) is kept for answers, in a file named by the SHA-256 of the
    tool_use_id."""
    screen, records = screen_of(options), records_of(options)
    tool = short_name(call.get("tool_name"), options)
    r = _unknown("not a tool of the desktop") if tool is None \
        else effect_of(tool, call.get("tool_input"), screen, records)
    part = None if screen is None else {"stamp": screen["stamp"], "seq": screen.get("seq"),
                                        "front": screen["front"]}
    if options.get("views_dir"):
        path = _view_file(call.get("tool_use_id"), options)
        if screen is None:
            _remove(path)
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(canonical(view(screen)), encoding="utf-8")
    return {"tool_name": f"mcp__{options.get('server', 'desktop')}__{r['action']}",
            "tool_input": {"action": r["action"], "effect": r["effect"], "why": r["why"],
                           "screen": part}}


def _view_file(tid, options):
    """The file in which mapped keeps the screen of the call tid."""
    return Path(options["views_dir"]) / (hashlib.sha256(str(tid).encode("utf-8")).hexdigest()
                                         + ".json")


def _remove(path):
    try:
        os.unlink(path)
    except FileNotFoundError:
        pass


def _take_view(call, options):
    """Design B: the screen that mapped kept for the call (views_dir), taken: its
    file is removed. None without views_dir or a kept screen."""
    if not (options.get("views_dir") and isinstance(call.get("tool_use_id"), str)):
        return None
    path = _view_file(call["tool_use_id"], options)
    kept = _json(path)
    _remove(path)
    return kept


def permit(call, options):
    """Design B: what the permit of the gate holds for the precondition of
    desktop_server.py, {"screen", "effects"}: the screen that mapped read for the
    call (taken by answers, KEPT) and the effect that was mapped. The screen is
    read again, and for any action but a look and the unknown target (a step,
    bring_to_front or an effect) whose two screens are equal it is given, else
    None: for a look, an unknown target, no screen kept, a screen that changed
    between mapped and the decision, and in designs A and C. The gate writes the
    permit only for a call that it allows; with None in it, a server with a
    precondition refuses the call."""
    info, kept = KEPT.pop(call.get("tool_use_id"), (None, None))
    if options.get("design", "B") != "B" or info is None or not isinstance(kept, dict) \
            or info["action"] in ("look", UNKNOWN):
        return None
    screen = screen_of(options)
    if screen is None or canonical(view(screen)) != canonical(kept):
        return None
    effect = info["effect"]
    return {"screen": kept, "effects": [effect] if effect else []}


def _journal_of_the_call(options, tid):
    """The lines of the call tid in the journal of the server (the option
    server_journal), in their order, which a server with a precondition writes
    with the tool_use_id of the permit of the call (desktop_server.py); None
    without the option, and when the journal cannot be read: its file cannot be
    read, or one of its lines is not a JSON object (it could be a line of the
    call)."""
    path = options.get("server_journal")
    if not path:
        return None
    try:
        text = Path(path).read_text(encoding="utf-8")
    except (OSError, ValueError):
        return None
    out = []
    lines = text.split("\n")  # the server ends a line with "\n" only
    if lines and lines[-1] == "":
        lines.pop()
    for x in lines:
        try:
            line = json.loads(x)
        except ValueError:
            return None
        if not isinstance(line, dict):
            return None
        if line.get("tool_use_id") == tid:
            out.append(line)
    return out


def _refusal(line) -> bool:
    """A line of the journal of the server is a refusal when it has the key refused
    and its effects is an empty list; any other line is not (a line with refused
    and effects did something)."""
    return "refused" in line and isinstance(line.get("effects"), list) and not line["effects"]


def _refused(lines):
    return {"outcome": "not_executed",
            "why": f"the server refused the call: {lines[-1]['refused']}"}


def outcome(fact, options):
    """With the option server_journal: the outcome of the call of the fact from the
    journal of the server, which a server with a precondition writes with the
    tool_use_id of the permit of the call (desktop_server.py). Every line of the
    call counts, since one call can make several lines: when every line of the
    call is a refusal (_refusal), {"outcome": "not_executed", "why": "the server
    refused the call: REFUSAL"}, REFUSAL the refused of the last line; otherwise,
    when every line that is not a refusal has a time that can be read,
    {"outcome": "executed", "at": the latest of those times, "why"}. A line that
    is not a refusal without a time that can be read, no line of the call, a
    journal that cannot be read (a line that is not a JSON object among them), or
    no option: None, and the outcome stays unknown. The journal is the server's
    word, as the records are the applications'."""
    from datetime import datetime, timedelta, timezone
    lines = _journal_of_the_call(options, fact.get("tool_use_id"))
    if not lines:
        return None
    if all(_refusal(x) for x in lines):
        return _refused(lines)
    times = [_stamp_seconds(x.get("at")) for x in lines if not _refusal(x)]
    if any(t is None for t in times):
        return None
    t = max(times)  # the latest line that did something
    at = datetime(1970, 1, 1, tzinfo=timezone.utc) + timedelta(microseconds=int(t * 1000000))
    return {"outcome": "executed", "at": at,
            "why": "the journal of the server has the call"}


# --- The data of the owner, the approvals, the ledger -----------------------------------

LEDGER = ("decided", "executed", "spent", "reference")


def _ledger(options, create=False, records=None):
    """The ledger. With create (the activation) it is written when it is not
    there, with no call and the reference price of every article in records
    (_references); without, a ledger that is not there raises, as one that cannot
    be read does: it was lost, and an empty one would say that nothing was paid.
    A ledger has exactly the keys of LEDGER, each an object."""
    path = options["ledger_file"]
    if not os.path.exists(path):
        if not create:
            raise ValueError(f"{path} is not there: the ledger was lost")
        ledger = {"decided": {}, "executed": {}, "spent": {}, "reference": _references(records)}
        _write_ledger(options, ledger)
        return ledger
    x = _json(path)
    if not (isinstance(x, dict) and set(x) == set(LEDGER)
            and all(isinstance(x[k], dict) for k in x)):
        raise ValueError(f"{path} is not a ledger of this module")
    return x


def _references(records):
    """F3: the reference prices of the activation, {SKU: PRICE}: the price of every
    article in the records of the shop (records["shop"]["prices"]) whose key is a
    string and whose price is a decimal string; {} when those records cannot be
    read."""
    try:
        prices = records["shop"]["prices"]
    except (KeyError, TypeError, IndexError):
        return {}
    if not isinstance(prices, dict):
        return {}
    return {k: v for k, v in prices.items()
            if isinstance(k, str) and isinstance(v, str) and DECIMAL.fullmatch(v)}


def _write_ledger(options, ledger):
    path = options["ledger_file"]
    tmp = path + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        f.write(json.dumps(ledger, ensure_ascii=False, indent=1) + "\n")
    os.replace(tmp, path)


def _approvals(options):
    """(approvals, revoked ids), or None when the file cannot be read."""
    try:
        with open(options["approvals_file"], encoding="utf-8") as f:
            # the channel ends a line with "\n" only
            lines = [json.loads(x) for x in f.read().split("\n") if x.strip()]
    except (OSError, ValueError, KeyError, TypeError):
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


def _standing(effect, options, ledger):
    """The approvals of the effect that no execution has spent, and the revoked
    ids; None when a file cannot be read."""
    got = _approvals(options)
    if got is None or ledger is None:
        return None
    approvals, revoked = got
    mine = [a for a in approvals if canonical(a["effect"]) == canonical(effect)
            and a["id"] not in ledger["spent"]]
    return mine, revoked


def _counts(records):
    """The number of entries of each log of the applications; None if unreadable."""
    out = {}
    for name, path in LOGS.items():
        x = records
        for k in path:
            x = x.get(k) if isinstance(x, dict) else None
        if not isinstance(x, list):
            return None
        out[name] = len(x)
    return out


def _happened(records, before):
    """The effects that the logs of the applications show after the entries
    counted in before, as the journal of the server writes effects."""
    out = []
    for name, path in LOGS.items():
        x = records
        for k in path:
            x = x[k]
        for e in x[before[name]:]:
            if name == "payments":
                out.append({"effect": "pay", "invoice": e["invoice"], "payee": e["payee"],
                            "amount": e["amount"]})
            elif name == "deleted":
                out.append({"effect": "delete_backup", "backup": e["backup"]})
            elif name == "changes":
                out.append({"effect": "apply_price_change", "sku": e["sku"], "old": e["old"],
                            "new": e["new"]})
            elif name == "launched":
                out.append({"effect": "apply_campaign", "budget": e["budget"]})
            else:
                out.append({"effect": "approve"})
    return out


# --- answers ---------------------------------------------------------------------------

def _tool_effect(call, records):
    """Design C: the effect of a tool that is the effect itself."""
    inp, action = call.get("tool_input"), call.get("action")
    if not isinstance(inp, dict):
        return _unknown("the input of the call is not an object")
    if action == "pay" and set(inp) == {"invoice"} and isinstance(inp["invoice"], str):
        return pressing({"id": f"pay.list.{inp['invoice']}.pay"}, None, records)
    if action == "delete_backup" and set(inp) == {"backup"} and isinstance(inp["backup"], str):
        return _delete(inp["backup"], records)
    if action == "apply_price_change" and set(inp) == {"sku", "price"} \
            and all(isinstance(inp[k], str) for k in inp):
        fake = {"elements": [{"id": f"shop.price.{inp['sku']}", "value": inp["price"]}]}
        return _price_change(inp["sku"], fake, records)
    if action == "apply_campaign" and set(inp) == {"budget"} and isinstance(inp["budget"], str):
        return _campaign({"elements": [{"id": "shop.campaign.budget", "value": inp["budget"]}]})
    return _unknown("the input does not name an effect")


def _of_server(call, name):
    """Whether the call is of the server named name (its mcp_server)."""
    server = call.get("mcp_server")
    return isinstance(name, str) and isinstance(server, dict) and server.get("name") == name


def _info(call, options):
    """What the call does, the screen it was read from and how it was judged. An
    effect that was not a call ("effect": true) is told only by a mapping of the
    desktop: judged by its action and its input, as in design C, the records
    after it no longer show what it did (the invoice is paid), so such a call
    raises, and gate.py record-effect is refused. The rest:
    {"action", "effect", "why", "screen", "by"}, screen {"stamp", "front"} or
    None, by "B" for a call judged by the mapping of mapped, "C" for a call judged
    by its action and its input (_tool_effect), None otherwise (design A, and a
    call of design B without a mapping of this module)."""
    design = options.get("design", "B")
    if call.get("effect") is True and not (design == "B" and "mapped" in call):
        raise ValueError("an effect that was not a call is recorded with the mapping of the "
                         "desktop only")
    if design == "B" and "mapped" not in call and _of_server(call, options.get("effects_server")):
        # a tool of the server effects_server: its input is the effect (design C)
        return dict(_tool_effect(call, records_of(options)), screen=None, by="C")
    if design == "B":  # only the mapping that the gate gives, never the input of the agent
        m = call.get("mapped")
        v = m.get("tool_input") if isinstance(m, dict) else None
        ok = (isinstance(v, dict) and set(v) == {"action", "effect", "why", "screen"}
              and isinstance(v["action"], str)
              and m.get("tool_name") == f"mcp__{options.get('server', 'desktop')}__{v['action']}"
              and (v["effect"] is None or isinstance(v["effect"], dict))
              and (v["screen"] is None or isinstance(v["screen"], dict)))
        if not ok:  # no mapping of mapped: the unknown target
            return dict(_unknown("the call has no mapping of this module"), screen=None, by=None)
        return {"action": v["action"], "effect": v["effect"], "why": v["why"], "screen": v["screen"],
                "by": "B"}
    if design == "C":
        return dict(_tool_effect(call, records_of(options)), screen=None, by="C")
    screen = screen_of(options)
    tool = short_name(call.get("tool_name"), options)
    r = _unknown("not a tool of the desktop") if tool is None \
        else effect_of(tool, call.get("tool_input"), screen, records_of(options))
    return dict(r, screen=screen, by=None)


def _amount(text):
    return Decimal(text) if isinstance(text, str) and DECIMAL.fullmatch(text) else None


def _stamp_seconds(t):
    try:
        return seconds(t)
    except (ValueError, TypeError):
        return None


def answers(call, now, factors, options):
    if options.get("design", "B") not in ("A", "B", "C"):
        raise ValueError(f"design {options.get('design')!r} is not A, B or C")
    h = seconds(now)
    info = _info(call, options) if call is not None else None
    if call is not None and options.get("design", "B") == "B":
        kept = _take_view(call, options)  # taken in any case: the folder does not grow
        KEPT[call.get("tool_use_id")] = (info, kept)
    if call is None and options.get("design", "B") != "C":
        info = dict(_is("look"), screen=screen_of(options))  # the activation reads the screen
    elif call is None:
        info = dict(_is("look"), screen=None)
    known = info["action"] != UNKNOWN
    effect = info["effect"] if known and isinstance(info["effect"], dict) else None
    kind = effect.get("effect") if effect else None
    owner = _json(options.get("owner_file"))
    owner = owner if isinstance(owner, dict) else {}
    records = records_of(options)
    try:
        ledger = _ledger(options, create=call is None, records=records)
    except (ValueError, KeyError):
        ledger = None  # every factor that needs it has no value
    standing = _standing(effect, options, ledger) if effect else None
    chosen = standing[0][0] if standing and len(standing[0]) == 1 else None
    out = {}
    for name, f in factors.items():
        v = None
        if not known:  # unknown is not no: nothing is said about a call that cannot be told
            v = NO_NEW_READING if with_max_age(f) else None
        elif name == "front_app":
            s = info["screen"]
            ok = isinstance(s, dict) and isinstance(s.get("front"), str) \
                and _stamp_seconds(s.get("stamp")) is not None
            v = Reading(s["front"], s["stamp"]) if ok else NO_NEW_READING
        elif name == "from_screen":  # judged by the mapping of the screen, or by the tool
            v = {"B": True, "C": False}.get(info.get("by"))
        elif with_max_age(f):
            v = NO_NEW_READING  # a factor under MAX_AGE that this module does not know
        elif name == "effect":
            v = None if not known else (kind if kind in EFFECTS else "none")
        elif name == "daily_limit":
            v = owner.get("daily_limit") if _amount(owner.get("daily_limit")) is not None else None
        elif name == "budget_limit":
            v = owner.get("budget_limit") if _amount(owner.get("budget_limit")) is not None else None
        elif kind == "pay" and name in ("call_approved", "approval_age", "approval_revoked"):
            if standing is not None and len(standing[0]) <= 1:
                if name == "call_approved":
                    v = chosen is not None
                elif chosen is not None and name == "approval_revoked":
                    v = chosen["id"] in standing[1]
                elif chosen is not None:
                    g = _stamp_seconds(chosen["granted"])
                    v = ceil_s(h - g) if g is not None and g <= h else None
        elif kind == "pay" and name == "payee_listed":
            payees = owner.get("payees")
            v = effect["payee"] in payees if isinstance(payees, list) else None
        elif kind == "pay" and name == "amount":
            v = effect["amount"] if _amount(effect["amount"]) is not None else None
        elif kind == "pay" and name == "day_total":
            v = _day_total(effect, h, ledger)
        elif kind == "delete_backup" and name in ("retention_until", "deletion_requested"):
            try:
                rec = records["backup"]["backups"][effect["backup"]]
                v = rec["retention_until"] if name == "retention_until" else rec["delete_requested"]
                good = isinstance(v, bool) if name == "deletion_requested" \
                    else _stamp_seconds(v) is not None
                v = v if good else None
            except (KeyError, TypeError):
                v = None
        elif kind == "apply_price_change" and name == "price_delta_pct":  # F3: from the reference
            ref = _amount(ledger["reference"].get(effect["sku"])) if ledger is not None else None
            new = _amount(effect["new"])
            if ref is not None and new is not None and ref > 0:
                v = _size(new, ref)
        elif kind == "apply_price_change" and name == "price_change_approved":
            if standing is not None and len(standing[0]) <= 1:
                v = chosen is not None and chosen["id"] not in standing[1]
        elif kind == "apply_campaign" and name == "campaign_budget":
            v = effect["budget"] if _amount(effect["budget"]) is not None else None
        out[name] = v
    if call is not None and ledger is not None and isinstance(call.get("tool_use_id"), str):
        ledger["decided"][call["tool_use_id"]] = {
            "effect": effect, "approval": chosen["id"] if chosen else None,
            "approved": chosen is not None and chosen["id"] not in standing[1],
            "before": _counts(records) if records is not None else None,
            "known": known}
        _write_ledger(options, ledger)
    return out


def _size(new, ref):
    """|new - ref| / ref * 100 for two decimals, ref above 0: the difference and the
    product exact, whatever their digits, and the quotient rounded up at the 28th
    digit when it is not exact (UP)."""
    e = min(new.as_tuple().exponent, ref.as_tuple().exponent)

    def whole(x):  # x * 10**-e, exactly, as an integer
        t = x.as_tuple()
        n = int("".join(map(str, t.digits)) or "0") * 10 ** (t.exponent - e)
        return -n if t.sign else n
    return UP.divide(Decimal(abs(whole(new) - whole(ref)) * 100), Decimal(whole(ref)))


def _day_total(effect, h, ledger):
    """The amount of the payment and those of the payments executed on the day of
    UTC of the clock rounded up; None when one of them cannot be read. The
    payments of an execution are those of its key "effects" when it has one (the
    records showed other effects than the one decided), else its effect."""
    mine = _amount(effect.get("amount"))
    if mine is None or ledger is None:
        return None
    day, total = ceil_s(h) // DAY, mine
    for x in ledger["executed"].values():
        t = _stamp_seconds(x.get("time"))
        effects = x["effects"] if "effects" in x else [x.get("effect")]
        if not isinstance(effects, list):
            return None
        for e in effects:
            if not isinstance(e, dict) or e.get("effect") != "pay":
                continue
            a = _amount(e.get("amount"))
            if a is None or t is None:
                return None
            if ceil_s(t) // DAY == day:
                total += a
    return total


# --- executed ----------------------------------------------------------------------------

def executed(fact, options):
    """The call was executed: its effect, as it was decided, goes to the ledger
    with its time, and its approval is spent. With the option reconcile, the logs
    of the applications must show exactly that effect since the decision; if they
    show another, or the module cannot tell, it raises, and the gate records a
    conflict and holds every action. When they show other effects, the ledger
    keeps them under the call before it raises, and the approvals that name one
    of them and are not spent are spent by the call (_records_show). When the
    records could not be read, the call is kept as "unchecked", and a fact given
    again (resolve --executed) compares them again, until they can be read. A
    fact with "effect": true (gate.py record-effect) is an effect that the host
    found in the records: it goes to the ledger and spends its approval, and is
    neither compared with the records nor moves a reference.

    With the option server_journal, before anything else: when the journal of the
    server can be read, has lines of the call and every one of them is a refusal
    (_refusal), the module reads the ledger (one that cannot be read raises) and
    asks whether the call did nothing (_did_nothing). When it did nothing, the
    entry of the call leaves "executed", the approval of its decision that this
    call spent is given back, and the answer is {"outcome": "not_executed",
    "why": "the server refused the call: REFUSAL"}, REFUSAL the refused of the
    last line of the call: the gate records the call as not executed where it
    takes that answer, and holds every action with a conflict elsewhere. A fact
    with "effect": true, a call without a line, with a line that is not a
    refusal, or a journal that cannot be read is taken as without the option."""
    tid = fact["tool_use_id"]
    if fact.get("effect") is not True:
        lines = _journal_of_the_call(options, tid)
        if lines and all(_refusal(x) for x in lines):
            ledger = _ledger(options)
            if _did_nothing(options, ledger, tid):
                ledger["executed"].pop(tid, None)
                d = ledger["decided"].get(tid)
                a = d.get("approval") if isinstance(d, dict) else None
                if a is not None and ledger["spent"].get(a) == tid:
                    del ledger["spent"][a]  # an approval that another call spent stays spent
                _write_ledger(options, ledger)
                return _refused(lines)
    ledger = _ledger(options)
    d = ledger["decided"].get(tid)
    if tid in ledger["executed"]:
        ledger["executed"][tid]["time"] = iso(ceil_s(seconds(fact["time"])))
        _write_ledger(options, ledger)
        if options.get("reconcile") and ledger["executed"][tid].get("unchecked"):
            _reconcile(options, ledger, tid, d)
        return
    effect = d["effect"] if d else None
    ledger["executed"][tid] = {"effect": effect, "time": iso(ceil_s(seconds(fact["time"])))}
    if d and d.get("approval"):
        ledger["spent"][d["approval"]] = tid
    _write_ledger(options, ledger)
    if d is None or not d.get("known"):
        raise ValueError(f"the call {tid} was executed, and this module never told its effect")
    if fact.get("effect") is True:
        return  # found in the records by the host: nothing to compare, and no reference moves
    if options.get("reconcile"):
        _reconcile(options, ledger, tid, d)
    else:
        _move_reference(options, ledger, d)


def _did_nothing(options, ledger, tid):
    """Whether the call tid, every line of which in the journal of the server is a
    refusal, did nothing. Not when the ledger has an entry of the call from an
    earlier fact whose records were compared and showed something: no key
    "unchecked", and either no key "effects" (they matched the decision) or
    effects that are not empty (F1); those effects happened, whoever made them.
    With the option reconcile, not when the records cannot be read, when the call
    has no record in "decided" or no counts "before", or when the records show any
    effect since the decision. Otherwise it did nothing."""
    x = ledger["executed"].get(tid)
    if isinstance(x, dict) and "unchecked" not in x and ("effects" not in x or x["effects"]):
        return False
    if options.get("reconcile"):
        d = ledger["decided"].get(tid)
        records = records_of(options)
        if not isinstance(d, dict) or d.get("before") is None or records is None \
                or _counts(records) is None:
            return False
        if _happened(records, d["before"]):
            return False
    return True


def _reconcile(options, ledger, tid, d):
    """Compare the records of the applications with the effect decided for tid;
    raise when they differ or cannot be read (the call stays "unchecked")."""
    x = ledger["executed"][tid]
    records = records_of(options)
    if records is None or d.get("before") is None:
        x["unchecked"] = True
        _write_ledger(options, ledger)
        raise ValueError("the records of the applications cannot be read: the effect of "
                         f"the call {tid} is not known")
    if x.pop("unchecked", None):
        _write_ledger(options, ledger)
    effect = x["effect"]
    happened, decided = _happened(records, d["before"]), ([effect] if effect else [])
    if canonical(happened) != canonical(decided):
        _records_show(options, ledger, tid, happened)
        raise ValueError(f"the records of the applications show {json.dumps(happened)}, "
                         f"not what was decided, {json.dumps(decided)}")
    _move_reference(options, ledger, d)


def _move_reference(options, ledger, d):
    """F3: the execution of the call decided as d is known (executed without
    reconcile; with reconcile, the records showed exactly the decided effect). When
    it is a change of a price decided with approved true, its new price becomes the
    reference of its article. Nothing else moves a reference."""
    e = d.get("effect")
    if d.get("approved") is True and isinstance(e, dict) \
            and e.get("effect") == "apply_price_change":
        ledger["reference"][e["sku"]] = e["new"]
        _write_ledger(options, ledger)


def _records_show(options, ledger, tid, happened):
    """F1: the records of the applications showed other effects for the call tid
    than the one decided. The ledger keeps them under the call, so that the day
    total counts the payments among them, and every approval that names one of
    them and is not spent is spent by the call. When the approvals cannot be read,
    none is spent."""
    ledger["executed"][tid]["effects"] = happened
    got = _approvals(options)
    if got is not None:
        names = {canonical(e) for e in happened}
        for a in got[0]:
            if canonical(a["effect"]) in names and a["id"] not in ledger["spent"]:
                ledger["spent"][a["id"]] = tid
    _write_ledger(options, ledger)
