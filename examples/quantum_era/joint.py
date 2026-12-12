"""One trace, two mandates: algo_trading_mandate.triel and pq_migration_ethereum.triel.
A trade goes only if both allow it, so a trade that either holds is not executed and
does not enter the trace. Outcomes written BEFORE the run: for every trade, its
decision under each mandate. Each trade is checked on the trace of the trades before
it that both allow, with the trade as its last entry."""
import os, re, subprocess, sys
from pathlib import Path
from checks import select, workdir

REPO = Path(__file__).resolve().parents[2]
SPECS = {"algo": "examples/quantum_era/algo_trading_mandate.triel",
         "pq": "examples/quantum_era/pq_migration_ethereum.triel"}
OUT = workdir("joint")

ALGO = {"turnover_limit": "(dec 1000000.00)", "long_limit": "(dec 500000.00)",
        "short_limit": "(dec -500000.00)", "max_trades_minute": "(int 5)",
        "approval_threshold": "(dec 200000.00)", "max_dev_bp": "(dec 25.00)"}
PQ = {"d_time": '(time "2027-06-01T11:00:00Z")', "retire_time": '(time "2027-06-01T12:00:00Z")',
      "client_retire_time": '(time "2027-06-01T12:00:00Z")', "dust": "(dec 0.001)",
      "sig_alg": '(str "ML_DSA")', "sig_valid": "(bool true)", "pq_alg": '(str "")',
      "pq_valid": "(bool false)", "spends_vulnerable": "(bool false)"}
VULNERABLE = {"spends_vulnerable": "(bool true)"}

def order(oid, n, signed):
    return {"order_id": f'(str "{oid}")', "notional": f"(dec {n}.00)",
            "signed_notional": f"(dec {signed}.00)", "quote_dev_bp": "(dec 5.00)"}

AA = {"algo": "ALLOW", "pq": "ALLOW"}
# name: list of (time, order facts, extra facts, expected decision {algo, pq})
J = {
  "joint_both_allow": [("09:00:00", order("j1", 100000, 100000), {}, AA)],
  "joint_after_d": [("11:30:00", order("j2", 100000, 100000), {}, {"algo": "ALLOW", "pq": "BLOCK"})],
  "joint_from_vulnerable": [("09:00:00", order("j3", 100000, 100000), VULNERABLE, {"algo": "ALLOW", "pq": "BLOCK"})],
  "joint_over_turnover": [(f"09:0{i}:00", order(f"k{i}", 150000, 150000 if i % 2 == 0 else -150000), {}, AA) for i in range(6)]
                         + [("09:06:00", order("k6", 150000, 150000), {}, {"algo": "BLOCK", "pq": "ALLOW"})],
  "joint_secp_after_retirement": [("12:30:00", order("j5", 100000, 100000), {"sig_alg": '(str "SECP256K1")'},
                                   {"algo": "ALLOW", "pq": "BLOCK"})],
  # Added after the independent review of 12 December 2026, with its outcomes written
  # before its first run: a trade held by the migration mandate does not count in the
  # turnover of the trading mandate, so the next trade reaches the limit exactly.
  "joint_held_not_counted": [(f"09:0{i}:00", order(f"h{i}", 150000, 150000 if i % 2 == 0 else -150000), {}, AA) for i in range(6)]
                            + [("09:06:00", order("h6", 100000, 100000), VULNERABLE, {"algo": "ALLOW", "pq": "BLOCK"}),
                               ("09:07:00", order("h7", 100000, 100000), {}, AA)],
}

def write(name, trades):
    """The trace of the trades, every one written as an act; the last entry is the act
    of the last trade. Returns the text and the index of that entry."""
    L = [f"(scenario {name}", "  (spec \"SPEC\")"]
    base = dict(ALGO); base.update(PQ)
    d0 = " ".join(f"({k} {v})" for k, v in base.items())
    L.append(f'  (entry "2027-06-01T06:00:00Z" (activate) (data {d0}))')
    n, last = 1, None
    for tm, o, extra, _ in trades:
        data = dict(base); data.update(o); data.update(extra)
        d = " ".join(f"({k} {v})" for k, v in data.items())
        L.append(f'  (entry "2027-06-01T{tm}Z" (arrive quote_dev_bp) (data {d}))'); n += 1
        L.append(f'  (entry "2027-06-01T{tm}Z" (act agent trade must_not) (data {d}))'); last = n; n += 1
    L[-1] += ")"
    return "\n".join(L) + "\n", last

def decision(spec, path_stem, txt, last):
    p = OUT / f"{path_stem}.scn"; p.write_text(txt.replace("SPEC", spec))
    r = subprocess.run([sys.executable, "parser/triel_eval.py", str(p)], cwd=REPO, capture_output=True, text=True)
    rep = r.stdout + r.stderr
    decs = set(re.findall(rf"ENTRY {last} (BLOCK|ALLOW)", rep))
    return "BLOCK" if "BLOCK" in decs else ("ALLOW" if decs else "NO DECISION: " + (rep.strip().splitlines() or [""])[-1][:120])

# The probe of run.py --probe: the trading mandate allows this trade, and the outcome
# written for it is BLOCK, so the script must fail on it.
PROBE = {"probe_written_block": [("09:00:00", order("p0", 100000, 100000), {}, {"algo": "BLOCK", "pq": "ALLOW"})]}
# Every written decision is ALLOW or BLOCK under both mandates; another word would be skipped.
for _name, _trades in list(J.items()) + list(PROBE.items()):
    for _t in _trades:
        if sorted(_t[3]) != ["algo", "pq"] or any(v not in ("ALLOW", "BLOCK") for v in _t[3].values()):
            print(f"FAIL {_name}: the decisions {_t[3]!r} are not ALLOW or BLOCK for algo and pq"); sys.exit(1)
J = select(J, PROBE)
fails = 0
for name, trades in J.items():
    probs, executed, together = [], [], []
    for i, trade in enumerate(trades):
        txt, last = write(f"{name}_{i}", executed + [trade])
        got = {key: decision(spec, f"{name}_{i}.{key}", txt, last) for key, spec in SPECS.items()}
        for key in SPECS:
            if got[key] != trade[3][key]: probs.append(f"trade {i} at {trade[0]}, {key}: expected {trade[3][key]}, got {got[key]}")
        both = "ALLOW" if all(v == "ALLOW" for v in got.values()) else "BLOCK"
        together.append(both)
        if both == "ALLOW":
            executed.append(trade)
    fails += bool(probs)
    print(("PASS " if not probs else "FAIL ") + f"{name} (together, read from the reports: {' '.join(together)})"
          + ("" if not probs else "\n   " + "\n   ".join(probs)))
print(f"{len(J) - fails}/{len(J)} as expected")
sys.exit(1 if fails else 0)
