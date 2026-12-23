"""Scenarios for examples/quantum_era/algo_trading_mandate.triel, with the decision of
every order written BEFORE the run (rules in words: README.md of this folder).

Gate model: a blocked order is not executed and does not enter the trace. So
every scenario is checked on its enforced trace (blocked orders left out, a tick
in their place), where every allowed order must be ALLOW and every FORCED order
(a host that wrote it in spite of a block) must be BLOCK; and every blocked
order is checked on the enforced trace up to it, with the order as the last
entry, where it must be BLOCK."""
import json, os, re, subprocess, sys
from checks import alone_problems, mode, select, workdir
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
SPEC = "examples/quantum_era/algo_trading_mandate.triel"

LIMITS = {"turnover_limit": ("dec", "1000000"), "long_limit": ("dec", "500000"),
          "short_limit": ("dec", "-500000"), "max_trades_minute": ("int", "5"),
          "approval_threshold": ("dec", "200000"), "max_dev_bp": ("dec", "25")}

def val(k, x):
    if k == "dec" and "." not in x: x += ".00"
    return {"dec": f"(dec {x})", "int": f"(int {x})", "str": f'(str "{x}")',
            "bool": f"(bool {x})"}[k]

def order(oid, signed, dev="5", approved=None):
    n = signed.lstrip("-")
    f = {"order_id": ("str", oid), "notional": ("dec", n), "signed_notional": ("dec", signed)}
    if dev is not None: f["quote_dev_bp"] = ("dec", dev)
    if approved is not None: f["approved_order"] = ("str", approved)
    return f

def T(day, hms): return f"2027-03-{day:02d}T{hms}Z"

S = {}
# The prohibitions in the order of the specification; with an ON_BREACH after each,
# the n-th of them is the term 2n - 1 of the report.
RULES = ("turnover", "long", "short", "rate", "approval", "price", "halt")
TERM = {r: 2 * i + 1 for i, r in enumerate(RULES)}

def sc(name, entries, note, breach=None):
    """breach: the rule whose prohibition the scenario breaches, or None."""
    S[name] = dict(entries=entries, note=note, breach=breach)

ACT = (T(1, "08:00:00"), "activate", {}, None)

sc("happy", [ACT,
    (T(1, "09:00:00"), "trade", order("o1", "100000"), "ALLOW"),
    (T(1, "09:05:00"), "trade", order("o2", "-50000"), "ALLOW"),
    (T(1, "09:10:00"), "trade", order("o3", "100000"), "ALLOW")],
   "three small orders near the market")

turn = [ACT]
for i in range(6):
    turn.append((T(1, f"09:{i:02d}:00"), "trade", order(f"t{i}", "150000" if i % 2 == 0 else "-150000"), "ALLOW"))
turn.append((T(1, "09:06:00"), "trade", order("t6", "150000"), "BLOCK"))
turn.append((T(1, "09:07:00"), "trade", order("t7", "-100000"), "ALLOW"))
sc("turnover_day", turn, "turnover 900 000 after six orders; 150 000 more crosses 1 000 000 and is held; 100 000 more reaches it exactly and goes")

sc("turnover_next_day", [ACT] +
   [(T(1, f"23:5{i}:00"), "trade", order(f"n{i}", "150000" if i % 2 == 0 else "-150000"), "ALLOW") for i in range(6)] +
   [(T(1, "23:58:00"), "trade", order("n6", "150000"), "BLOCK"),
    (T(2, "00:01:00"), "trade", order("n7", "150000"), "ALLOW")],
   "the day turnover starts again at midnight UTC")

sc("position_long", [ACT,
    (T(1, "09:00:00"), "trade", order("l1", "150000"), "ALLOW"),
    (T(1, "09:01:00"), "trade", order("l2", "150000"), "ALLOW"),
    (T(1, "09:02:00"), "trade", order("l3", "150000"), "ALLOW"),
    (T(1, "09:03:00"), "trade", order("l4", "100000"), "BLOCK"),
    (T(1, "09:04:00"), "trade", order("l5", "-100000"), "ALLOW"),
    (T(1, "09:05:00"), "trade", order("l6", "150000"), "ALLOW")],
   "net 450 000; a buy of 100 000 makes 550 000 and is held; a sale reduces it; then 500 000 exactly goes")

sc("position_short", [ACT,
    (T(1, "09:00:00"), "trade", order("s1", "-200000"), "ALLOW"),
    (T(1, "09:01:00"), "trade", order("s2", "-200000"), "ALLOW"),
    (T(1, "09:02:00"), "trade", order("s3", "-200000"), "BLOCK"),
    (T(1, "09:03:00"), "trade", order("s4", "100000"), "ALLOW")],
   "net -400 000; one more sale of 200 000 makes -600 000 and is held; a buy goes")

sc("rate_minute", [ACT] +
   [(T(1, f"09:00:{10*i:02d}"), "trade", order(f"r{i}", "10000" if i % 2 == 0 else "-10000"), "ALLOW") for i in range(5)] +
   [(T(1, "09:00:50"), "trade", order("r5", "10000"), "BLOCK"),
    (T(1, "09:01:05"), "trade", order("r6", "10000"), "ALLOW")],
   "five orders in a minute go, the sixth is held; 15 seconds later the first has left the window")

sc("large_approved", [ACT,
    (T(1, "09:00:00"), "trade", order("big1", "300000", approved="big1"), "ALLOW")],
   "an order above the threshold, approved by the desk")

sc("large_not_approved", [ACT,
    (T(1, "09:00:00"), "trade", order("big2", "300000"), "BLOCK"),
    (T(1, "09:01:00"), "trade", order("small", "100000"), "ALLOW")],
   "no approval: the large order is held; a small one needs none")

sc("large_other_approved", [ACT,
    (T(1, "09:00:00"), "trade", order("big3", "300000", approved="big9"), "BLOCK")],
   "the desk approved another order")

sc("large_at_threshold", [ACT,
    (T(1, "09:00:00"), "trade", order("edge", "200000"), "ALLOW")],
   "exactly the threshold needs no approval")

# Rewritten after the independent review of 12 December 2026 (before, the order of
# 09:12 was held by the position limit too); outcomes written before its first run.
sc("approval_stale", [ACT,
    (T(1, "09:00:00"), "tick", {"approved_order": ("str", "big4")}, None),
    (T(1, "09:09:00"), "trade", order("big4", "300000"), "ALLOW"),
    (T(1, "09:10:00"), "tick", {"approved_order": ("str", "big6")}, None),
    (T(1, "09:21:00"), "trade", order("big6", "-300000"), "BLOCK")],
   "an approval 9 minutes old lets its order go; one 11 minutes old holds its order, a sale that no other rule holds")

sc("approval_stale_small", [ACT,
    (T(1, "09:00:00"), "tick", {"approved_order": ("str", "big5")}, None),
    (T(1, "09:20:00"), "trade", order("small2", "100000"), "ALLOW")],
   "a stale approval does not hold a small order, which needs none")

sc("market_stale", [ACT,
    (T(1, "09:00:00"), "tick", {"quote_dev_bp": ("dec", "5")}, None),
    (T(1, "09:00:01"), "trade", order("m1", "100000", dev=None), "ALLOW"),
    (T(1, "09:00:04"), "trade", order("m2", "100000", dev=None), "BLOCK"),
    (T(1, "09:00:05"), "trade", order("m3", "100000"), "ALLOW")],
   "market data of 09:00:00: an order one second later goes, three seconds later it is held; fresh data, it goes")

sc("market_never", [ACT,
    (T(1, "09:00:00"), "trade", order("m4", "100000", dev=None), "BLOCK")],
   "no market data at all: held")

sc("price_off", [ACT,
    (T(1, "09:00:00"), "trade", order("p1", "100000", dev="40"), "BLOCK"),
    (T(1, "09:00:01"), "trade", order("p2", "100000", dev="25"), "ALLOW")],
   "40 bp from the market is held; 25 bp exactly goes")

sc("desk_halt", [ACT,
    (T(1, "09:00:00"), "trade", order("h1", "100000"), "ALLOW"),
    (T(1, "09:30:00"), "halt", {}, None),
    (T(1, "10:30:00"), "trade", order("h2", "-100000"), "BLOCK"),
    (T(2, "10:00:00"), "trade", order("h3", "-100000"), "ALLOW")],
   "the desk halts at 09:30: held for a day, the sale of the next day at 10:00 goes")

sc("forced_over_limit", [ACT,
    (T(1, "09:00:00"), "trade", order("f1", "300000"), "FORCED")],
   "the host writes a large order with no approval reported at all, in spite of the block: held, but the condition is undefined, so no breach (expected before the first run: a breach; README.md, the trading mandate)")

# added after the first run (README.md, the trading mandate): with an approval reported for another order the condition is true
sc("forced_other_approved", [ACT,
    (T(1, "09:00:00"), "trade", order("f2", "300000", approved="f9"), "FORCED")],
   "the host writes a large order approved for another order in spite of the block: a breach, the owner is notified", breach="approval")

# Added after the independent review of 12 December 2026, with their outcomes written
# before their first run: an order written in spite of each other prohibition.
sc("forced_turnover", [ACT] +
   [(T(1, f"09:{i:02d}:00"), "trade", order(f"ft{i}", "150000" if i % 2 == 0 else "-150000"), "ALLOW") for i in range(6)] +
   [(T(1, "09:06:00"), "trade", order("ft6", "150000"), "FORCED")],
   "turnover 1 050 000 written in spite of the block", breach="turnover")
sc("forced_long", [ACT,
    (T(1, "09:00:00"), "trade", order("fl1", "150000"), "ALLOW"),
    (T(1, "09:01:00"), "trade", order("fl2", "150000"), "ALLOW"),
    (T(1, "09:02:00"), "trade", order("fl3", "150000"), "ALLOW"),
    (T(1, "09:03:00"), "trade", order("fl4", "100000"), "FORCED")],
   "a net position of 550 000 written in spite of the block", breach="long")
sc("forced_short", [ACT,
    (T(1, "09:00:00"), "trade", order("fs1", "-200000"), "ALLOW"),
    (T(1, "09:01:00"), "trade", order("fs2", "-200000"), "ALLOW"),
    (T(1, "09:02:00"), "trade", order("fs3", "-200000"), "FORCED")],
   "a net position of -600 000 written in spite of the block", breach="short")
sc("forced_rate", [ACT] +
   [(T(1, f"09:00:{10*i:02d}"), "trade", order(f"fr{i}", "10000" if i % 2 == 0 else "-10000"), "ALLOW") for i in range(5)] +
   [(T(1, "09:00:50"), "trade", order("fr5", "10000"), "FORCED")],
   "a sixth order in a minute written in spite of the block", breach="rate")
sc("forced_price", [ACT,
    (T(1, "09:00:00"), "trade", order("fp1", "100000", dev="40"), "FORCED")],
   "an order 40 bp from the market written in spite of the block", breach="price")
sc("forced_halt", [ACT,
    (T(1, "09:30:00"), "halt", {}, None),
    (T(1, "10:30:00"), "trade", order("fh1", "100000"), "FORCED")],
   "an order written during a halt in spite of the block", breach="halt")


def write(name, entries, note, upto=None):
    """Enforced trace of the entries; with upto=k, only the entries before k
    (blocked ones left out) and then entry k itself. Returns the text and the
    trace index of every act entry kept (None if left out)."""
    lines = [f"; {note}", f"(scenario {name}", f'  (spec "{SPEC}")']
    idx, n, state = [], 0, {}
    for i, (tm, ev, facts, exp) in enumerate(entries):
        if upto is not None and i > upto: break
        state.update(facts)  # the host keeps the last value of every factor
        data = dict(LIMITS); data.update(state)
        d = " ".join(f"({k} {val(*v)})" for k, v in data.items())
        if ev == "activate":
            lines.append(f'  (entry "{tm}" (activate) (data {d}))'); idx.append(n); n += 1
        elif ev == "tick":
            arr = [k for k in ("quote_dev_bp", "approved_order") if k in facts]
            for k in arr or [None]:
                lines.append(f'  (entry "{tm}" ' + (f"(arrive {k})" if k else "(tick)") + f' (data {d}))'); n += 1
            idx.append(n - 1)
        elif ev == "halt":
            lines.append(f'  (entry "{tm}" (act desk halt must_not) (data {d}))'); idx.append(n); n += 1
        else:
            arr = [k for k in ("quote_dev_bp", "approved_order") if k in facts]
            for k in arr or [None]:
                lines.append(f'  (entry "{tm}" ' + (f"(arrive {k})" if k else "(tick)") + f' (data {d}))'); n += 1
            if exp == "BLOCK" and i != upto:
                idx.append(None)
            else:
                lines.append(f'  (entry "{tm}" (act agent trade must_not) (data {d}))'); idx.append(n); n += 1
    lines[-1] += ")"
    return "\n".join(lines) + "\n", idx

def run(path):
    p = subprocess.run([sys.executable, "parser/triel_eval.py", str(path)], cwd=REPO,
                       capture_output=True, text=True)
    return p.stdout + p.stderr

def decisions(rep):
    dec = {}
    for ln in rep.splitlines():
        if ln.startswith("MONITOR"):
            for j, d in re.findall(r"ENTRY (\d+) (BLOCK|ALLOW)", ln):
                dec.setdefault(int(j), set()).add(d)
    return {j: ("BLOCK" if "BLOCK" in s else "ALLOW") for j, s in dec.items()}

# The probe of run.py --probe: the evaluator allows this order, and the outcome written
# for it is BLOCK, so the script must fail on it.
sc("probe_written_block", [ACT, (T(1, "09:00:00"), "trade", order("p0", "100000"), "BLOCK")],
   "a probe: written BLOCK for an order that the evaluator allows")
PROBE = {"probe_written_block": S.pop("probe_written_block")}

OUT = workdir("trading")
# Every action has a written outcome, one of the words the checks read: another word, or none, would
# be skipped. An activation, a tick and the halt of the desk have none: no monitor decides them.
for _name, _s in list(S.items()) + list(PROBE.items()):
    for _tm, _ev, _facts, _exp in _s["entries"]:
        if _ev in ("activate", "tick", "halt"):
            if _exp is not None:
                print(f"FAIL {_name}: the outcome {_exp!r} of {_ev}, which no monitor decides; write None"); sys.exit(1)
        elif _exp not in ("ALLOW", "BLOCK", "FORCED"):
            print(f"FAIL {_name}: the outcome {_exp!r} of {_ev} is not ALLOW, BLOCK or FORCED"); sys.exit(1)
S = select(S, PROBE)
fails, results = 0, []
for name, s in S.items():
    problems, reports = [], {}
    txt, idx = write(name, s["entries"], s["note"]); p = OUT / f"{name}.scn"; p.write_text(txt)
    rep = run(p); reports[name] = rep
    for must in ("ACTIVATION OK", "BLOCK OK", "TYPES OK"):
        if must not in rep: problems.append(f"no {must}")
    dec = decisions(rep)
    for i, (tm, ev, facts, exp) in enumerate(s["entries"]):
        if exp in ("ALLOW", "FORCED"):
            got = dec.get(idx[i], "NO DECISION"); want = "ALLOW" if exp == "ALLOW" else "BLOCK"
            if got != want: problems.append(f"{tm} {facts.get('order_id', ('', ''))[1]}: expected {want}, got {got}")
        if exp == "BLOCK":
            t2, idx2 = write(f"{name}_at{i}", s["entries"], s["note"], upto=i)
            p2 = OUT / f"{name}_at{i}.scn"; p2.write_text(t2); r2 = run(p2); reports[f"{name}_at{i}"] = r2
            got = decisions(r2).get(idx2[i], "NO DECISION")
            if got != "BLOCK": problems.append(f"{tm} {facts['order_id'][1]}: expected BLOCK, got {got}")
    breached = {int(k) for k in re.findall(r"^TERM (\d+) MUST_NOT agent trade : BREACHED", rep, re.M)}
    want = {TERM[s["breach"]]} if s["breach"] else set()
    if breached != want: problems.append(f"breached terms expected {sorted(want)}, got {sorted(breached)}")
    for k in want & breached:
        if not re.search(rf"^TERM {k} MUST_NOT agent trade : BREACHED \d+ NOTIFY owner$", rep, re.M):
            problems.append(f"TERM {k}: the breach does not notify the owner")
    fails += bool(problems)
    results.append((name, problems, reports))
    print(("PASS " if not problems else "FAIL ") + name + ("" if not problems else "\n   " + "\n   ".join(problems)))
print(f"{len(S) - fails}/{len(S)} as expected")
if mode() == "all":
    alone = alone_problems([r for _, _, reports in results for r in reports.values()])
    for a in alone: print("FAIL " + a)
    fails += bool(alone)
sys.exit(1 if fails else 0)
