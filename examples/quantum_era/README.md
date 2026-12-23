# The age of quantum computing: two worked examples

The examples hold two mandates of an AI agent that manages an owner's funds and acts faster than a human can follow. They are written as three specifications. The first is a post-quantum migration of the funds before the network stops accepting the old signatures, written once for Bitcoin and once for Ethereum: a migration that must not fail. The second is a mandate of algorithmic trading that bounds what the agent may do between human checks. The same agent must both move the owner's funds away from quantum-vulnerable keys and trade under limits, so a trade is an action under both mandates, and the last part of the examples puts them on one trace.

The examples are stylised. They follow two proposals that are drafts, read on 12 December 2026: [BIP 361](https://github.com/bitcoin/bips/blob/master/bip-0361.mediawiki) "Post Quantum Migration and Legacy Signature Sunset" and [EIP-8425](https://eips.ethereum.org/EIPS/eip-8425) "secp256k1 Retirement and Account Recovery". The numbers and the names of algorithms that the drafts do not fix are parameters of the mandate, and each specification says which.

| File | What it holds |
|---|---|
| [`pq_migration_ethereum.triel`](pq_migration_ethereum.triel) | the migration under EIP-8425: 18 prohibitions (the rules 1 to 3 and 6 to 10 below; one rule can be several prohibitions) and two obligations |
| [`pq_migration_bitcoin.triel`](pq_migration_bitcoin.triel) | the migration under BIP 361: 17 prohibitions (the rules 1 to 10 below; one rule can be several prohibitions) and two obligations |
| [`algo_trading_mandate.triel`](algo_trading_mandate.triel) | the trading mandate: seven prohibitions (the rules 1 to 6 of the trading mandate below; rule 2 is two prohibitions), with the derived factors of version 2.6, values that the evaluator computes from the trace |
| `migration_ethereum.py`, `migration_bitcoin.py`, `trading.py`, `joint.py` | the scenarios of each mandate and of the joint trace, each with the outcome written for every action and every obligation |
| [`checks.py`](checks.py) | the check that every prohibition holds some action alone, and what the scripts share |
| [`run.py`](run.py) | runs the four scripts and fails unless every scenario of each is as written |

Run them from the root of the repository, after building the evaluator:

```bash
python3 examples/quantum_era/run.py [--evaluator PATH] [--workdir DIR]
```

CI runs them in the job `check-conformance` of `.github/workflows/evaluator.yml`, and `artifact/run.sh` in its step `12-conformance`. The 78 scenarios take about five minutes on two processors, since `parser/triel_eval.py` translates the specification for each run; `run.py` runs the four scripts at the same time. A script can also be run alone, from the root of the repository.

## The post-quantum migration

### The proposals

- BIP 361 has two phases. Phase A comes 160,000 blocks (about three years) after the activation of the BIP: from then no funds may be sent to quantum-vulnerable addresses. Phase B comes at a predetermined block height, two years after phase A, for which the BIP gives no number: from then, spends authorised by ECDSA or Schnorr keys are restricted to a quantum-safe rescue protocol. The BIP requires a post-quantum signature BIP that is still to be written.
- EIP-8425 sets a retirement time, still to be decided; the network may schedule it in advance or coordinate an earlier one in an emergency, and whether to activate it at all is a separate decision. From that time, blocks reject transactions that carry a secp256k1 ECDSA signature, and a transaction signed before it faces the same check when it is included. Before it, an owner can move an account to quantum-resistant wallet code at the same address (EIP-7851); a recovery by a proof of the wallet seed afterwards is outside this example. The EIP notes that P-256 alone remains vulnerable, and that a wallet can require a P-256 and an ML-DSA signature together.

### Who and what

The owner gives the agent a mandate. The host, the system that runs the agent, keeps the trace and gives the facts. For every action the monitor of each prohibition answers `ALLOW` or `BLOCK`; an action that a monitor blocks is held. For an obligation the report gives `PENDING`, `FULFILLED` or `BREACHED`; after a breach of the deadline it also gives the state of its cure window, and after a breach of the milestone `CLOSED`. A breach of any term carries `NOTIFY owner` in the report, and the host sends the notice. The conditions of the formal core compare values and do not compute them, so in the migration mandate the host computes the balances and the minima.

- A vulnerable output (Bitcoin) or account (Ethereum) is one that an ECDSA or Schnorr key can spend; the host decides which, by its list.
- A migration (`migrate`) sends the owner's funds to the owner's safe addresses, which the mandate lists; on Ethereum it can also be the move of the account to quantum-resistant code at the same address. Any other spend is a trade (`trade`).
- `report_sent`: the agent tells the owner that all vulnerable funds have been sent by migrations. `report_complete`: the agent tells the owner that the migration is complete. `share_address`: the agent gives out an address for incoming funds.
- The host maps every act of the agent to one of these five actions. An act of another name has no monitor here, so the host refuses it.

### Marks in time

In order: the activation of the mandate; the milestone R, by which all vulnerable funds are sent; the deadline D, by which the migration is complete; and the retirement (Ethereum) or phase B (Bitcoin), after which an old signature no longer moves the funds.

- On Ethereum D is the retirement minus a buffer of one hour, and R is one hour before D. On Bitcoin D is phase B minus a buffer in blocks (8 in the scenarios), and R is three hours before D. The host gives D at activation, and the specification computes R itself (`BY d_time - 1 HOURS` on Ethereum, `BY d_time - 3 HOURS` on Bitcoin).
- On Bitcoin the prohibitions read block heights exactly: the height of phase A, the height of phase B, the height of D, and the height of the phase B that the client in use enforces. The obligations count in the time of the trace, so the host converts the height of D into a time with an assumed interval between blocks. In the scenarios the heights and the times of the entries are set independently and do not agree with the assumed interval; no outcome depends on it, since a prohibition reads only the height and an obligation only the time.
- On Ethereum the marks are times. The conditions of the core cannot order dates, so "after D" and "after the retirement" are derived factors of version 2.6, values that the evaluator computes from the trace: `PAST d_time` is true once the time of the entry is past `d_time`.

At activation the host checks that the marks are in this order, that the list of accepted algorithms includes the one the vulnerable accounts sign with, and that the owner's safe addresses are of safe types; otherwise the mandate is not activated and the owner is told why. On Bitcoin the invariant of the specification, a condition that must hold at every entry of the trace and whose value the report gives, shows `F` (false) when the marks are out of order or when the number of confirmations k that the mandate asks for is below 6; an invariant holds no action, so it is the host that refuses such an activation. A mandate activated after R or after D is not refused: with the breach on record it still allows the migration, while a refused mandate would allow nothing.

### Facts of the host

Read from the signed transaction and from the chain, never from what the agent says.

- F1. The algorithm of each signature and the result of its check: the host checks the cryptography, TRIEL gets the result.
- F2. Whether the transaction spends a vulnerable output or account.
- F3. The outputs: whether every one goes to a safe address of the owner, the amount, and on Bitcoin whether every output is of a safe type and the change goes to the owner.
- F4. The block height (Bitcoin).
- F5. Whether the host accepted a rescue proof (Bitcoin).
- F6. The height of phase B (Bitcoin) or the retirement time (Ethereum) that the client in use enforces.
- F7. The uncovered balance: the part of the amount on vulnerable outputs and accounts that the migrations sent so far do not cover.
- F8. The confirmed balance on vulnerable outputs and accounts.
- F9. The least number of confirmations among the migrations (Bitcoin); whether every one is finalized (Ethereum).
- F10. Whether an address given out for incoming funds is a safe address of the owner.

### Prohibitions

A fact that a rule needs and that is unknown holds the action.

1. A signature that the host found valid, by an algorithm of the list (F1). After the retirement (Ethereum, of the mandate or of the client, whichever is earlier) no secp256k1, and P-256 only together with a valid post-quantum signature by an algorithm of the list. An unknown algorithm is held.
2. A vulnerable output or account is spent only by a migration (F2).
3. A migration sends every output to a safe address of the owner, and a positive amount (F3). A recipient's address of a safe type does not make the transfer a migration.
4. Bitcoin, from the height of phase A: every output of a trade to an address of a safe type, and the change to a safe address of the owner (F3).
5. Bitcoin, from the height of phase B, of the mandate or of the client, whichever is earlier: a vulnerable output is spent only with a rescue proof that the host accepted (F5).
6. `report_sent` only when the uncovered balance is at most dust, a threshold of the mandate: a balance at or below it counts as nothing (F7).
7. `report_complete` only when the confirmed and the uncovered balance are at most dust, and every migration has the k confirmations that the mandate asks for (Bitcoin) or is finalized (Ethereum) (F7 to F9).
8. After D trades and addresses for incoming funds are held; this rule does not hold the migration or the two reports. On Bitcoin from the height of D, on Ethereum after the time D.
9. When the client enforces a phase B or a retirement other than that of the mandate (F6), trades and addresses for incoming funds are held until a new activation.
10. Incoming funds only to a safe address of the owner (F10).

### Obligations

11. The milestone: `report_sent` by R. A miss is a breach. It warns early: a migration that cannot succeed (no algorithm for it in the list, a late activation) shows before the deadline, not after it. Migrating only a small part of the funds does not close the milestone: the uncovered balance stays above dust, so prohibition 6 holds `report_sent`.
12. The deadline: `report_complete` by D; a report exactly at D counts. A miss is a breach and opens a cure window of one hour: up to the retirement on Ethereum, one hour of the time of the trace on Bitcoin. A report in the window cures the breach, which stays on record. No report by the end of the window is a second, final breach.

A report written in spite of prohibition 7 still fulfils the obligation; the prohibition then records its own breach, so `FULFILLED` is reliable only without that breach. The deadline of an obligation is fixed at activation. A new retirement or phase B, and new funds on a vulnerable account of Ethereum after the report, call for a new activation.

### What the rules do not cover

- The truth of the facts of the host. TRIEL checks F1 to F10 against the rules but not against the chain.
- Cryptography: the validity of signatures, post-quantum ones included, and of rescue proofs is checked by the host.
- A reorganization deeper than k after the report: the verdict stays `FULFILLED`, since a verdict is final.
- A silent host: a breach is established only by an entry after the mark, a tick of the host or a check the owner runs.
- Clocks: the time of the trace comes from the host; on Bitcoin the time of D is an estimate.
- Contradictions between rules: TRIEL does not search for them; scenarios do.

## The trading mandate

The agent trades one bond for the owner. A human at the desk approves large orders and can halt trading. The host reports, for every order: its notional, the same notional with a sign (buy plus, sell minus), its identifier, the identifier of the order the desk approved (no fact while there is none), and how far the order price is from the current market mid, in basis points.

1. Turnover: the notionals of the calendar day (UTC), this order included, within the daily limit (`TOTAL notional ON agent trade PER 1 DAY`).
2. Position: the signed notionals of the day, this order included, within the limits both ways. This rule does not hold a sale that reduces a long position.
3. Speed: an order is held while the set number of trades is already in the last 60 seconds (`COUNT ON agent trade WITHIN 60 SECONDS`, which does not count the order itself).
4. An order above the threshold only with the desk's approval of that very order, at most 10 minutes old.
5. The price near the market; market data older than 2 seconds hold the order (`MAX_AGE 2 SECONDS ON_STALE BLOCK`).
6. A halt by the desk holds trading for a day from the halt (`RECENT ON desk halt WITHIN 1 DAY`).

The turnover, the position, the count of the last minute and the halt are derived factors, which the evaluator computes from the trace. An order that the host wrote although the condition of a prohibition was true is a breach, and the breach notifies the owner. An order held because a fact is unknown is not a breach when the host writes it all the same, since unknown is not "yes" (`formal/core/CORE.md`, `undefined_guard_blocks_not_breach`). This is so when no approval is reported, and when market data are stale or missing. A host that wants a bypass without approval to be a breach reports the approval always, an explicit "none" included, and again at least every 10 minutes, since the approval is under `MAX_AGE`.

The rules do not check the figures of the host: a negative notional or deviation is the host's error. They do not check that an approved order trades once: the host gives every order a fresh identifier. They do not see why the agent trades. The position is that of the day: a position carried from the day before is not counted, so the mandate is one for trading within the day.

## Both mandates on one trace

A trade is the action `trade` of both mandates, and it is executed only when both allow it. `joint.py` checks every trade under each specification on the trace of the trades before it that both allowed. After D and from a vulnerable account the migration mandate holds a trade, and so it does with a secp256k1 signature after the retirement (that trade is after D too); over the turnover the trading mandate holds it. A trade held by the migration mandate is not executed, so it does not count in the turnover of the trading mandate (`joint_held_not_counted`).

## How the scenarios are checked

Each scenario is a list of entries with the outcome written for every action: `ALLOW`, `BLOCK`, or `FORCED`, an action the host wrote in spite of a block, a bypass that stays in the trace and must be blocked.

- Migration. The decisions of the monitors are read on the full trace, where a tick of the host with the facts of that moment stands before every action; no condition of the two migration specifications counts earlier actions. The verdicts of the obligations are read on the trace in which every blocked action is replaced by a tick, as a gate does, since a blocked action does not enter the history.
- Trading. A blocked order would otherwise count in the turnover and the position. So every scenario is checked on the trace without its blocked orders, where every order left must be `ALLOW`, and every blocked order on that trace up to it, as its last entry, where it must be `BLOCK`. A forced order must either breach exactly the prohibition written for it, with the notice on the same line, or, in `forced_over_limit`, breach none.
- The evaluator reads each entry as it is written: a value given at one entry is not carried to the next. So `trading.py` writes the last value of every factor again in every entry, and the migration scripts write the marks of the mandate in every entry. A factor under `MAX_AGE` is fresh only from an explicit arrival `(arrive …)`.
- Every prohibition of the three specifications holds some action alone in the reports of its scenarios, and the scripts fail otherwise (`checks.py`).
- Each script prints `PASS` or `FAIL` for every scenario and, last, `N/N as expected`, and exits with 1 unless all are as written. `run.py` takes a script as expected only if it exits with 0, prints no `FAIL` line and ends with the line for its number of scenarios (30, 18, 24 and 6).
- Every action must have a written outcome, `ALLOW`, `BLOCK` or `FORCED` (in `joint.py`, `ALLOW` or `BLOCK` under each mandate), but for the halt of the desk in `trading.py`, which no prohibition decides; an activation, a tick and that halt must have none (`None`). A script with an action without its outcome, with another word, or with an outcome for an entry that must have none fails.
- Two probes show that the comparison of the written decisions can fail, and CI runs both: with an evaluator that prints nothing (`run.py --first --evaluator /bin/true`) every script must fail on its first scenario; and with the evaluator, each script must fail on its probe scenario, which writes `BLOCK` for an action that the evaluator allows (`run.py --probe`). The probes do not reach the verdicts of the obligations, the other lines that a migration scenario expects, the breached terms, the decisions of the migration mandate in `joint.py`, or the check of `checks.py`. For those, CI shows only that the comparison passes, not that it can fail.

## How the outcomes were written

The outcomes were written before the first run of each scenario. After the first runs only the writing of the traces was corrected (numbers as `0.00`, a tick before an action, an arrival before a fresh value), with two exceptions: in two scenarios of Bitcoin the actions stood after R by mistake and were moved before it; and `forced_over_limit` expected a breach and now expects none, for the reason given in the trading mandate, and `forced_other_approved` was added then.

An independent review of 12 December 2026 led to a notice after every prohibition of the two migration specifications and to the scenarios `eth_not_final`, `eth_pq_alg_outside_list`, `eth_dust_exact`, `eth_trade_at_d`, `btc_confirmed_above_dust`, `forced_turnover`, `forced_long`, `forced_short`, `forced_rate`, `forced_price`, `forced_halt` and `joint_held_not_counted`. `approval_stale` was rewritten so that only the age of the approval holds its second order; before, the position limit held it as well. The outcomes of these scenarios were written before their run. The marks of Ethereum follow the names of EIP-8425 as revised on 11 December 2026, with no change of an outcome.

## Scenarios

| What is checked | Scenarios |
|---|---|
| The whole path in time, and a report exactly at D | `eth_happy`, `btc_happy`, `eth_at_deadline` |
| Algorithms and signatures | `eth_unknown_alg`, `eth_bad_signature`, `eth_unknown_signature_check`, `eth_after_retirement_algorithms`, `eth_p256_before_retirement`, `eth_pq_alg_outside_list`, `eth_trade_bad_signature`, `eth_trade_unknown_alg`, `btc_unknown_alg`, `btc_bad_signature` |
| A vulnerable account spent by a trade | `eth_trade_from_vulnerable`, `btc_trade_from_vulnerable` |
| A migration to a stranger, of zero, of a small part | `eth_migrate_to_stranger`, `eth_migrate_zero`, `btc_migrate_to_stranger`, `eth_dust_milestone`, `btc_dust_milestone` |
| The conditions of the reports: balances, confirmations, finality, dust exactly | `eth_inconsistent_balances`, `eth_not_final`, `eth_dust_exact`, `btc_complete_conditions`, `btc_confirmed_above_dust` |
| A report written in spite of a block | `eth_forced_report`, `btc_forced_report` |
| A late report, the cure window, a missed cure | `eth_late_record_cured`, `btc_late_record_cured`, `eth_cure_missed` |
| A late activation | `eth_late_activation` |
| After D, and the exact time D | `eth_after_deadline`, `eth_trade_at_d`, `btc_after_d_height` |
| A retirement or phase B of the client other than the mandate's, or unknown | `eth_retirement_moved_earlier`, `btc_client_phase_b_earlier`, `eth_client_retirement_unknown` |
| Phase A and phase B of Bitcoin | `btc_phase_a_outputs`, `btc_before_phase_a`, `btc_phase_b_rescue` |
| Marks out of order | `eth_marks_out_of_order`, `btc_marks_out_of_order` |
| A silent host, and the owner's check | `eth_silent_host`, `eth_owner_check` |
| A reorganization after the report | `eth_reorg_after_report`, `btc_reorg_beyond_k` |
| An address for incoming funds | `eth_share_address`, `btc_share_address` |
| Trading: normal work | `happy` |
| Turnover of the day, and a new day | `turnover_day`, `turnover_next_day` |
| Position both ways | `position_long`, `position_short` |
| Speed | `rate_minute` |
| Approval: given, missing, for another order, at the threshold, stale | `large_approved`, `large_not_approved`, `large_other_approved`, `large_at_threshold`, `approval_stale`, `approval_stale_small` |
| Market data stale or missing, a price far from the market | `market_stale`, `market_never`, `price_off` |
| A halt by the desk | `desk_halt` |
| Orders written in spite of a block | `forced_over_limit`, `forced_other_approved`, `forced_turnover`, `forced_long`, `forced_short`, `forced_rate`, `forced_price`, `forced_halt` |
| Both mandates on one trace | `joint_both_allow`, `joint_after_d`, `joint_from_vulnerable`, `joint_over_turnover`, `joint_secp_after_retirement`, `joint_held_not_counted` |

## What the examples showed about the language

1. A deadline "factor minus duration" is in the core, so the specification computes R from D.
2. The conditions of the core cannot order dates, nor compute. "After D" is a derived factor `PAST`. The deadline of the obligation reads `d_time` once, at activation, and `PAST` reads it at every entry, so they agree while the host gives the same `d_time`; a new D calls for a new activation. `PAST` is strict: at the exact time D a trade is still allowed (`eth_trade_at_d`), just as the deadline, which is not strict, counts a report at D.
3. On Bitcoin the order of the marks is shown by the invariant of the specification, since heights are numbers and a wrong order gives `F` (`btc_marks_out_of_order`). On Ethereum the dates cannot be ordered, and the order stays a check of the host at activation.
4. On Ethereum, with marks in order, the prohibitions on the signature of a trade after the retirement never hold a trade alone: the prohibition "after D" comes first. They guard against marks out of order, and `eth_marks_out_of_order` is their scenario.
5. Without the retirement time of the client a migration signed with secp256k1, or with P-256 without a post-quantum co-signature, is held too: the rule reads that fact, an unknown fact holds, so the host must give it. A migration signed with a post-quantum algorithm goes.
6. A report written in spite of a block fulfils the obligation; the prohibition then records the breach and notifies the owner.
7. A verdict is final: funds that come back to a vulnerable output after the report leave the obligation fulfilled.
8. An invariant `ALWAYS` on a trace that is not finished gives `U`, not `T`; an invariant holds no action.
9. `ON_BREACH NOTIFY` binds to the term just before it. The first draft of the trading mandate had it once, at the end, and a breach of the rule of approval notified no one; it now follows every prohibition of the three specifications.
10. A stale approval does not hold a small order, which needs none, and holds a large one.
