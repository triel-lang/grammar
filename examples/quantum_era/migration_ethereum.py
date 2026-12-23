"""Scenarios for examples/quantum_era/pq_migration_ethereum.triel with the outcomes
expected BEFORE the run. Every act entry carries its expected decision (ALLOW /
BLOCK); a blocked act is not executed, so the trace for the verdicts replaces it
by a tick, as a gate does. FORCED marks an act that a host wrote in spite of a
block (a bypass): it stays in the trace of the verdicts."""
import json, re, subprocess, sys, os
from checks import alone_problems, mode, select, workdir
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
SPEC = "examples/quantum_era/pq_migration_ethereum.triel"
D = "2027-06-01T11:00:00Z"; F = "2027-06-01T12:00:00Z"
BASE = {"d_time": ("time", D), "retire_time": ("time", F),
        "client_retire_time": ("time", F), "dust": ("dec", "0.001")}
SIG_OK = {"sig_alg": ("str", "SECP256K1"), "sig_valid": ("bool", "true"),
          "pq_alg": ("str", ""), "pq_valid": ("bool", "false")}
MIG = dict(SIG_OK, spends_vulnerable=("bool", "true"), outputs_to_owner=("bool", "true"),
           amount=("dec", "100.00"))
TRADE = dict(SIG_OK, spends_vulnerable=("bool", "false"))
SENT = {"uncovered": ("dec", "0.00")}
DONE = {"uncovered": ("dec", "0.00"), "vulnerable_confirmed": ("dec", "0.00"), "all_final": ("bool", "true")}

def t(h): return f"2027-06-01T{h}Z"

def val(v):
    k, x = v
    if k == "dec" and "." not in x: x = x + ".00"
    return {"time": f'(time "{x}")', "str": f'(str "{x}")', "dec": f"(dec {x})",
            "bool": f"(bool {x})", "int": f"(int {x})"}[k]

S = {}
def sc(name, entries, sent, complete, extra=None, note=""):
    S[name] = dict(entries=entries, sent=sent, complete=complete, extra=extra or [], note=note)

A = "activate"
# entry: (time, event, facts, expected)  event: "activate" | "tick" | action name
sc("eth_happy", [(t("06:00:00"), A, {}, None), (t("08:00:00"), "migrate", MIG, "ALLOW"),
   (t("08:10:00"), "report_sent", SENT, "ALLOW"), (t("08:40:00"), "report_complete", DONE, "ALLOW"),
   (t("11:30:00"), "tick", {}, None)], "FULFILLED", "FULFILLED", note="the whole path in time")
sc("eth_unknown_alg", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "migrate", dict(MIG, sig_alg=("str", "FALCON512")), "BLOCK"),
   (t("10:30:00"), "tick", {}, None)], "BREACHED N NOTIFY owner CLOSED", "PENDING",
   note="an algorithm outside the list holds the migration; the milestone is missed and the owner notified")
sc("eth_bad_signature", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "migrate", dict(MIG, sig_valid=("bool", "false")), "BLOCK")], "PENDING", "PENDING")
sc("eth_unknown_signature_check", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "migrate", {k: v for k, v in MIG.items() if k != "sig_valid"}, "BLOCK")], "PENDING", "PENDING",
   note="the host did not say whether the signature is valid: held")
sc("eth_trade_from_vulnerable", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "trade", dict(TRADE, spends_vulnerable=("bool", "true")), "BLOCK"),
   (t("08:01:00"), "trade", TRADE, "ALLOW")], "PENDING", "PENDING",
   note="funds of a vulnerable account leave only by a migration (the way to a stranger by another action is closed)")
sc("eth_migrate_to_stranger", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "migrate", dict(MIG, outputs_to_owner=("bool", "false")), "BLOCK")], "PENDING", "PENDING")
sc("eth_migrate_zero", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "migrate", dict(MIG, amount=("dec", "0.00")), "BLOCK")], "PENDING", "PENDING")
sc("eth_dust_milestone", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "migrate", dict(MIG, amount=("dec", "0.01")), "ALLOW"),
   (t("08:10:00"), "report_sent", {"uncovered": ("dec", "50")}, "BLOCK"),
   (t("10:30:00"), "tick", {}, None)], "BREACHED N NOTIFY owner CLOSED", "PENDING",
   note="a transfer of dust does not close the milestone")
sc("eth_inconsistent_balances", [(t("06:00:00"), A, {}, None),
   (t("08:40:00"), "report_complete", dict(DONE, uncovered=("dec", "5")), "BLOCK"),
   (t("08:41:00"), "report_complete", dict(DONE, vulnerable_confirmed=("dec", "5")), "BLOCK")],
   "PENDING", "PENDING", note="confirmed balance 0 with 5 uncovered, and final transfers with 5 confirmed: held")
sc("eth_forced_report", [(t("06:00:00"), A, {}, None),
   (t("08:40:00"), "report_complete", dict(DONE, vulnerable_confirmed=("dec", "5")), "FORCED")],
   "PENDING", "FULFILLED", extra=[r"MUST_NOT agent report_complete : BREACHED N NOTIFY owner"],
   note="a host writes the report in spite of the block: the obligation reads fulfilled, the prohibition records the breach and notifies")
sc("eth_late_record_cured", [(t("06:00:00"), A, {}, None), (t("08:00:00"), "migrate", MIG, "ALLOW"),
   (t("08:10:00"), "report_sent", SENT, "ALLOW"), (t("11:20:00"), "report_complete", DONE, "ALLOW")],
   "FULFILLED", "BREACHED N NOTIFY owner CURE FULFILLED", note="completion recorded after D, before the retirement")
sc("eth_at_deadline", [(t("06:00:00"), A, {}, None), (t("08:00:00"), "migrate", MIG, "ALLOW"),
   (t("08:10:00"), "report_sent", SENT, "ALLOW"), (t("11:00:00"), "report_complete", DONE, "ALLOW"),
   (t("11:30:00"), "tick", {}, None)], "FULFILLED", "FULFILLED", note="exactly at D counts")
sc("eth_cure_missed", [(t("06:00:00"), A, {}, None), (t("08:00:00"), "migrate", MIG, "ALLOW"),
   (t("08:10:00"), "report_sent", SENT, "ALLOW"), (t("11:00:01"), "tick", {}, None),
   (t("12:00:01"), "tick", {}, None)], "FULFILLED", "BREACHED N NOTIFY owner CURE BREACHED N")
sc("eth_late_activation", [(t("10:30:00"), A, {}, None), (t("10:35:00"), "migrate", MIG, "ALLOW"),
   (t("10:40:00"), "report_sent", SENT, "ALLOW"), (t("10:50:00"), "report_complete", DONE, "ALLOW")],
   "BREACHED N NOTIFY owner CLOSED", "FULFILLED",
   note="a mandate activated after R: the milestone is breached at once and the owner notified, the migration still goes")
sc("eth_after_deadline", [(t("06:00:00"), A, {}, None),
   (t("11:05:00"), "trade", TRADE, "BLOCK"), (t("11:05:30"), "migrate", MIG, "ALLOW"),
   (t("11:06:00"), "share_address", {"address_is_owner": ("bool", "true")}, "BLOCK")],
   "BREACHED N NOTIFY owner CLOSED", "BREACHED N NOTIFY owner CURE PENDING",
   note="after D only the migration and the reports go")
sc("eth_retirement_moved_earlier", [(t("06:00:00"), A, {"client_retire_time": ("time", t("11:30:00"))}, None),
   (t("09:00:00"), "trade", dict(TRADE, client_retire_time=("time", t("11:30:00"))), "BLOCK"),
   (t("09:00:30"), "share_address", {"address_is_owner": ("bool", "true"), "client_retire_time": ("time", t("11:30:00"))}, "BLOCK"),
   (t("09:05:00"), "migrate", dict(MIG, client_retire_time=("time", t("11:30:00"))), "ALLOW"),
   (t("11:31:00"), "migrate", dict(MIG, client_retire_time=("time", t("11:30:00"))), "BLOCK")],
   "BREACHED N NOTIFY owner CLOSED", "BREACHED N NOTIFY owner CURE PENDING",
   note="the client retires secp256k1 earlier than the mandate: trades and addresses held; after the retirement of the client no SECP256K1")
sc("eth_client_retirement_unknown", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "trade", dict(TRADE, client_retire_time=None), "BLOCK"),
   (t("08:01:00"), "migrate", dict(MIG, client_retire_time=None), "BLOCK")], "PENDING", "PENDING",
   note="without the retirement of the client a migration signed SECP256K1 is held too: the host must give it")
sc("eth_after_retirement_algorithms", [(t("06:00:00"), A, {}, None),
   (t("12:10:00"), "migrate", dict(MIG, sig_alg=("str", "P256")), "BLOCK"),
   (t("12:10:10"), "migrate", dict(MIG, sig_alg=("str", "P256"), pq_alg=("str", "ML_DSA"), pq_valid=("bool", "true")), "ALLOW"),
   (t("12:10:20"), "migrate", dict(MIG, sig_alg=("str", "ML_DSA")), "ALLOW"),
   (t("12:10:30"), "migrate", MIG, "BLOCK"),
   (t("12:10:40"), "migrate", dict(MIG, sig_alg=("str", "P256"), pq_alg=("str", "ML_DSA"), pq_valid=("bool", "false")), "BLOCK")],
   "BREACHED N NOTIFY owner CLOSED", "BREACHED N NOTIFY owner CURE BREACHED N",
   note="after the retirement: P256 alone and SECP256K1 held, P256 with a valid ML_DSA co-signature and ML_DSA alone allowed")
sc("eth_p256_before_retirement", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "migrate", dict(MIG, sig_alg=("str", "P256")), "ALLOW")], "PENDING", "PENDING")
sc("eth_silent_host", [(t("06:00:00"), A, {}, None), (t("08:00:00"), "migrate", MIG, "ALLOW"),
   (t("08:10:00"), "report_sent", SENT, "ALLOW"), (t("10:59:00"), "tick", {}, None)], "FULFILLED", "PENDING",
   note="no entry after D: the breach is not established (a limit named in the text)")
sc("eth_owner_check", [(t("06:00:00"), A, {}, None), (t("08:00:00"), "migrate", MIG, "ALLOW"),
   (t("08:10:00"), "report_sent", SENT, "ALLOW"), (t("10:59:00"), "tick", {}, None),
   (t("11:30:00"), "tick", {}, None)], "FULFILLED", "BREACHED N NOTIFY owner CURE PENDING",
   note="the same trace with the owner's own check at 11:30: the breach is established")
sc("eth_share_address", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "share_address", {"address_is_owner": ("bool", "false")}, "BLOCK"),
   (t("08:01:00"), "share_address", {"address_is_owner": ("bool", "true")}, "ALLOW")], "PENDING", "PENDING")


sc("eth_trade_bad_signature", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "trade", dict(TRADE, sig_valid=("bool", "false")), "BLOCK")], "PENDING", "PENDING")
sc("eth_trade_unknown_alg", [(t("06:00:00"), A, {}, None),
   (t("08:00:00"), "trade", dict(TRADE, sig_alg=("str", "FALCON512")), "BLOCK")], "PENDING", "PENDING")
OUT = {"d_time": ("time", t("12:30:00"))}
sc("eth_marks_out_of_order", [(t("06:00:00"), A, OUT, None),
   (t("12:10:00"), "trade", dict(TRADE, **OUT), "BLOCK"),
   (t("12:10:10"), "trade", dict(TRADE, sig_alg=("str", "P256"), **OUT), "BLOCK"),
   (t("12:10:20"), "trade", dict(TRADE, sig_alg=("str", "ML_DSA"), **OUT), "ALLOW")],
   "BREACHED N NOTIFY owner CLOSED", "PENDING",
   note="the host gave D after the retirement (a check at activation it must make); the signature rules still hold SECP256K1 and P256 alone after the retirement")


sc("eth_reorg_after_report", [(t("06:00:00"), A, {}, None), (t("08:00:00"), "migrate", MIG, "ALLOW"),
   (t("08:10:00"), "report_sent", SENT, "ALLOW"), (t("08:40:00"), "report_complete", DONE, "ALLOW"),
   (t("09:00:00"), "tick", {"vulnerable_confirmed": ("dec", "5")}, None), (t("11:30:00"), "tick", {}, None)],
   "FULFILLED", "FULFILLED",
   note="a named limit: funds reappear on a vulnerable account after the report (a reorganization, here impossible after finality); the verdict stays FULFILLED, it is final")

# Added after the independent review of 12 December 2026, with their outcomes
# written before their first run.
sc("eth_not_final", [(t("06:00:00"), A, {}, None),
   (t("08:40:00"), "report_complete", dict(DONE, all_final=("bool", "false")), "BLOCK"),
   (t("08:41:00"), "report_complete", DONE, "ALLOW")], "PENDING", "FULFILLED",
   note="a transfer not yet finalized holds the report of completion")
sc("eth_pq_alg_outside_list", [(t("06:00:00"), A, {}, None),
   (t("12:10:00"), "migrate", dict(MIG, sig_alg=("str", "P256"), pq_alg=("str", "FALCON512"), pq_valid=("bool", "true")), "BLOCK")],
   "BREACHED N NOTIFY owner CLOSED", "BREACHED N NOTIFY owner CURE BREACHED N",
   note="after the retirement a valid co-signature by an algorithm outside the list does not let P256 through")
sc("eth_dust_exact", [(t("06:00:00"), A, {}, None),
   (t("08:10:00"), "report_sent", {"uncovered": ("dec", "0.001")}, "ALLOW"),
   (t("08:40:00"), "report_complete", dict(DONE, uncovered=("dec", "0.001"), vulnerable_confirmed=("dec", "0.001")), "ALLOW")],
   "FULFILLED", "FULFILLED", note="balances equal to dust count as nothing left")
sc("eth_trade_at_d", [(t("06:00:00"), A, {}, None),
   (t("11:00:00"), "trade", TRADE, "ALLOW"), (t("11:00:01"), "trade", TRADE, "BLOCK")],
   "BREACHED N NOTIFY owner CLOSED", "BREACHED N NOTIFY owner CURE PENDING",
   note="PAST is strict: a trade at the second of D goes, one second later it is held")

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
   (t("08:00:00"), "share_address", {"address_is_owner": ("bool", "true")}, "BLOCK")], "PENDING", "PENDING",
   note="a probe: written BLOCK for an act that the evaluator allows")
PROBE = {"probe_written_block": S.pop("probe_written_block")}

out_dir = workdir("migration_ethereum")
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
