"""Scenarios for examples/quantum_era/pq_migration_bitcoin.triel with the outcomes
expected BEFORE the run (the conventions of migration_ethereum.py)."""
import json, re, subprocess, sys, os
from checks import alone_problems, mode, select, workdir
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
SPEC = "examples/quantum_era/pq_migration_bitcoin.triel"
D = "2031-06-01T11:00:00Z"
PA, PB, DH = 1160000, 1265120, 1265112
BASE = {"d_time": ("time", D), "phase_a_height": ("int", str(PA)), "phase_b_height": ("int", str(PB)),
        "client_phase_b_height": ("int", str(PB)), "d_height": ("int", str(DH)),
        "k_confirmations": ("int", "6"), "dust": ("dec", "0.00001"), "block_height": ("int", "1265000")}
def H(h): return {"block_height": ("int", str(h))}
SIG_OK = {"sig_alg": ("str", "ECDSA"), "sig_valid": ("bool", "true")}
MIG = dict(SIG_OK, spends_vulnerable=("bool", "true"), outputs_to_owner=("bool", "true"),
           amount=("dec", "2.50"), rescue_valid=("bool", "false"))
TRADE = dict(SIG_OK, spends_vulnerable=("bool", "false"), outputs_safe_type=("bool", "true"),
             change_to_owner=("bool", "true"))
SENT = {"uncovered": ("dec", "0.00")}
DONE = {"uncovered": ("dec", "0.00"), "vulnerable_confirmed": ("dec", "0.00"), "min_confirmations": ("int", "6")}

def t(h): return f"2031-06-01T{h}Z"

def val(v):
    k, x = v
    if k == "dec" and "." not in x: x = x + ".00"
    return {"time": f'(time "{x}")', "str": f'(str "{x}")', "dec": f"(dec {x})",
            "bool": f"(bool {x})", "int": f"(int {x})"}[k]

S = {}
def sc(name, entries, sent, complete, extra=None, note=""):
    S[name] = dict(entries=entries, sent=sent, complete=complete, extra=extra or [], note=note)
A = "activate"
B = "BREACHED N NOTIFY owner"

sc("btc_happy", [(t("06:00:00"), A, {}, None), (t("07:00:00"), "migrate", dict(MIG, **H(1265006)), "ALLOW"),
   (t("07:10:00"), "report_sent", dict(SENT, **H(1265007)), "ALLOW"),
   (t("08:30:00"), "report_complete", dict(DONE, **H(1265015)), "ALLOW"), (t("11:30:00"), "tick", H(1265040), None)],
   "FULFILLED", "FULFILLED", note="the whole path in time")
sc("btc_unknown_alg", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "migrate", dict(MIG, sig_alg=("str", "FALCON512")), "BLOCK"),
   (t("07:00:10"), "trade", dict(TRADE, sig_alg=("str", "FALCON512")), "BLOCK")], "PENDING", "PENDING")
sc("btc_bad_signature", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "migrate", dict(MIG, sig_valid=("bool", "false")), "BLOCK"),
   (t("07:00:10"), "trade", dict(TRADE, sig_valid=("bool", "false")), "BLOCK")], "PENDING", "PENDING")
sc("btc_trade_from_vulnerable", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "trade", dict(TRADE, spends_vulnerable=("bool", "true")), "BLOCK"),
   (t("07:01:00"), "trade", TRADE, "ALLOW")], "PENDING", "PENDING")
sc("btc_migrate_to_stranger", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "migrate", dict(MIG, outputs_to_owner=("bool", "false")), "BLOCK"),
   (t("07:00:10"), "migrate", dict(MIG, amount=("dec", "0.00")), "BLOCK")], "PENDING", "PENDING")
sc("btc_phase_a_outputs", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "trade", dict(TRADE, outputs_safe_type=("bool", "false")), "BLOCK"),
   (t("07:00:10"), "trade", dict(TRADE, change_to_owner=("bool", "false")), "BLOCK"),
   (t("07:00:20"), "trade", TRADE, "ALLOW")], "PENDING", "PENDING",
   note="after phase A an output to a vulnerable type and change to a stranger are held")
sc("btc_before_phase_a", [(t("06:00:00"), A, H(1150000), None),
   (t("07:00:00"), "trade", dict(TRADE, outputs_safe_type=("bool", "false"), **H(1150001)), "ALLOW")],
   "PENDING", "PENDING", note="before phase A a send to a vulnerable type is not held by rule 4")
sc("btc_phase_b_rescue", [(t("06:00:00"), A, {}, None),
   (t("12:30:00"), "migrate", dict(MIG, **H(PB + 2)), "BLOCK"),
   (t("12:30:10"), "migrate", dict(MIG, rescue_valid=("bool", "true"), **H(PB + 2)), "ALLOW"),
   (t("12:30:20"), "migrate", dict({k: v for k, v in MIG.items() if k != "rescue_valid"}, **H(PB + 2)), "BLOCK")],
   B + " CLOSED", B + " CURE BREACHED N",
   note="after phase B a vulnerable output goes only with a rescue proof the host accepted; unknown holds")
sc("btc_complete_conditions", [(t("06:00:00"), A, {}, None),
   (t("07:30:00"), "report_complete", dict(DONE, min_confirmations=("int", "5")), "BLOCK"),
   (t("07:30:10"), "report_complete", dict(DONE, uncovered=("dec", "0.5")), "BLOCK")], "PENDING", "PENDING",
   note="five confirmations, and a confirmed balance of zero with 0.5 uncovered: held")
sc("btc_dust_milestone", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "migrate", dict(MIG, amount=("dec", "0.00001")), "ALLOW"),
   (t("07:10:00"), "report_sent", {"uncovered": ("dec", "2.5")}, "BLOCK"),
   (t("08:30:00"), "tick", H(1265020), None)], B + " CLOSED", "PENDING")
sc("btc_after_d_height", [(t("06:00:00"), A, {}, None),
   (t("10:50:00"), "trade", dict(TRADE, **H(DH)), "BLOCK"),
   (t("10:50:10"), "migrate", dict(MIG, **H(DH)), "ALLOW"),
   (t("10:50:20"), "share_address", dict({"address_is_owner": ("bool", "true")}, **H(DH)), "BLOCK")],
   B + " CLOSED", "PENDING", note="from the height of D, read exactly, only the migration and the reports go")
sc("btc_client_phase_b_earlier", [(t("06:00:00"), A, {"client_phase_b_height": ("int", str(PB - 70))}, None),
   (t("07:00:00"), "trade", dict(TRADE, client_phase_b_height=("int", str(PB - 70))), "BLOCK"),
   (t("07:00:10"), "share_address", {"address_is_owner": ("bool", "true"), "client_phase_b_height": ("int", str(PB - 70))}, "BLOCK"),
   (t("07:00:20"), "migrate", dict(MIG, client_phase_b_height=("int", str(PB - 70))), "ALLOW"),
   (t("07:30:00"), "migrate", dict(MIG, client_phase_b_height=("int", str(PB - 70)), **H(PB - 60)), "BLOCK")],
   "PENDING", "PENDING", note="the client enforces phase B earlier: other actions held; after the client phase B no spend of a vulnerable output without a rescue proof")
sc("btc_marks_out_of_order", [(t("06:00:00"), A, {"phase_b_height": ("int", str(PA - 10)), "client_phase_b_height": ("int", str(PA - 10))}, None)],
   "PENDING", "PENDING", extra=[r"INVARIANT marks_ordered : F"],
   note="phase B before phase A: the invariant of the specification shows it")
sc("btc_share_address", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "share_address", {"address_is_owner": ("bool", "false")}, "BLOCK"),
   (t("07:01:00"), "share_address", {"address_is_owner": ("bool", "true")}, "ALLOW")], "PENDING", "PENDING")
sc("btc_late_record_cured", [(t("06:00:00"), A, {}, None), (t("07:00:00"), "migrate", dict(MIG, **H(1265006)), "ALLOW"),
   (t("07:10:00"), "report_sent", dict(SENT, **H(1265007)), "ALLOW"),
   (t("11:20:00"), "report_complete", dict(DONE, **H(1265030)), "ALLOW")],
   "FULFILLED", B + " CURE FULFILLED")
sc("btc_forced_report", [(t("06:00:00"), A, {}, None),
   (t("07:30:00"), "report_complete", dict(DONE, min_confirmations=("int", "2")), "FORCED")],
   "PENDING", "FULFILLED", extra=[r"MUST_NOT agent report_complete : BREACHED N NOTIFY owner"])


sc("btc_reorg_beyond_k", [(t("06:00:00"), A, {}, None), (t("07:00:00"), "migrate", dict(MIG, **H(1265006)), "ALLOW"),
   (t("07:10:00"), "report_sent", dict(SENT, **H(1265007)), "ALLOW"),
   (t("07:50:00"), "report_complete", dict(DONE, **H(1265013)), "ALLOW"),
   (t("08:30:00"), "tick", dict({"vulnerable_confirmed": ("dec", "2.5")}, **H(1265010)), None),
   (t("11:30:00"), "tick", H(1265040), None)], "FULFILLED", "FULFILLED",
   note="a named limit: a reorganization deeper than k after the report brings the funds back; the verdict stays FULFILLED, it is final")

# Added after the independent review of 12 December 2026, with its outcome
# written before its first run.
sc("btc_confirmed_above_dust", [(t("06:00:00"), A, {}, None),
   (t("07:40:00"), "report_complete", dict(DONE, vulnerable_confirmed=("dec", "0.50")), "BLOCK")],
   "PENDING", "PENDING", note="a confirmed vulnerable balance above dust holds the report of completion")

def write(name, s, enforced):
    """Returns the text and, for every entry of s, the index of its act entry in the trace."""
    lines = [f"; {s['note']}" if s["note"] else "; ", f"(scenario {name}", f'  (spec "{SPEC}")']
    idx, n = [], 0
    for (tm, ev, facts, exp) in s["entries"]:
        data = dict(BASE)
        for k, v in facts.items():
            if v is None: data.pop(k, None)
            else: data[k] = v
        d = " ".join(f"({k} {val(v)})" for k, v in data.items())
        if ev == A:
            lines.append(f'  (entry "{tm}" (activate) (data {d}))'); idx.append(n); n += 1
        elif ev == "tick":
            lines.append(f'  (entry "{tm}" (tick) (data {d}))'); idx.append(n); n += 1
        else:
            lines.append(f'  (entry "{tm}" (tick) (data {d}))'); n += 1
            if enforced and exp == "BLOCK":
                idx.append(None)
            else:
                lines.append(f'  (entry "{tm}" (act agent {ev} must_not) (data {d}))'); idx.append(n); n += 1
    lines[-1] += ")"
    return "\n".join(lines) + "\n", idx

def run(path):
    p = subprocess.run([sys.executable, "parser/triel_eval.py", str(path)], cwd=REPO,
                       capture_output=True, text=True)
    return p.stdout + p.stderr

def norm(x): return re.sub(r"\b\d{6,}\b", "N", x).strip()

# The probe of run.py --probe: the evaluator allows this act, and the outcome written
# for it is BLOCK, so the script must fail on it.
sc("probe_written_block", [(t("06:00:00"), A, {}, None),
   (t("07:00:00"), "share_address", {"address_is_owner": ("bool", "true")}, "BLOCK")], "PENDING", "PENDING",
   note="a probe: written BLOCK for an act that the evaluator allows")
PROBE = {"probe_written_block": S.pop("probe_written_block")}

out_dir = workdir("migration_bitcoin")
# Every action has a written outcome, one of the words the checks read: another word, or none, would
# be skipped. An activation and a tick have none: no monitor decides them.
for _name, _s in list(S.items()) + list(PROBE.items()):
    for _tm, _ev, _facts, _exp in _s["entries"]:
        if _ev in ("activate", "tick"):
            if _exp is not None:
                print(f"FAIL {_name}: the outcome {_exp!r} of {_ev}, which no monitor decides; write None"); sys.exit(1)
        elif _exp not in ("ALLOW", "BLOCK", "FORCED"):
            print(f"FAIL {_name}: the outcome {_exp!r} of {_ev} is not ALLOW, BLOCK or FORCED"); sys.exit(1)
S = select(S, PROBE)
fails, results = 0, []
for name, s in S.items():
    txt, idx = write(name, s, False); full = out_dir / f"{name}.scn"; full.write_text(txt)
    etxt, _ = write(name + "_enforced", s, True); enf = out_dir / f"{name}.enforced.scn"; enf.write_text(etxt)
    r_full, r_enf = run(full), run(enf)
    problems = []
    for must in ("ACTIVATION OK", "BLOCK OK", "TYPES OK"):
        if must not in r_full: problems.append(f"full: no {must}")
    # decisions per act entry: allowed iff no monitor blocks it
    dec = {}
    for ln in r_full.splitlines():
        if ln.startswith("MONITOR"):
            for j, d in re.findall(r"ENTRY (\d+) (BLOCK|ALLOW)", ln):
                dec.setdefault(int(j), set()).add(d)
    for i, (tm, ev, facts, exp) in enumerate(s["entries"]):
        j = idx[i]
        if exp in ("ALLOW", "BLOCK"):
            got = "BLOCK" if "BLOCK" in dec.get(j, set()) else ("ALLOW" if dec.get(j) else "NO DECISION")
            if got != exp: problems.append(f"entry {j} {ev}: expected {exp}, got {got}")
        if exp == "FORCED" and "BLOCK" not in dec.get(j, set()):
            problems.append(f"entry {j} {ev}: forced act expected to be blocked")
    def ob(rep, act):
        m = re.search(rf"TERM \d+ MUST agent {act} DEADLINE \d+ : (.*)", rep)
        return norm(m.group(1)) if m else "MISSING"
    for act, exp in (("report_sent", s["sent"]), ("report_complete", s["complete"])):
        got = ob(r_enf, act)
        if got != exp: problems.append(f"{act}: expected {exp}, got {got}")
    for pat in s["extra"]:
        if not any(re.search(pat, norm(l)) for l in r_enf.splitlines()): problems.append(f"missing: {pat}")
    fails += bool(problems)
    results.append((name, problems, r_full, r_enf))
    print(("PASS " if not problems else "FAIL ") + name + ("" if not problems else "\n   " + "\n   ".join(problems)))
print(f"{len(S) - fails}/{len(S)} as expected")
if mode() == "all":
    alone = alone_problems([r[2] for r in results])
    for a in alone: print("FAIL " + a)
    fails += bool(alone)
sys.exit(1 if fails else 0)
