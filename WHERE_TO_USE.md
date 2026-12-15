# Where to use TRIEL

A rule that several parties rely on is usually written in words, and each party checks the system against its own reading of them. A TRIEL specification gives the rule one precise meaning that a machine can check, so that the system that follows the rule and the audit of it are checked against the same text.

Take a rule from the examples of this repository: an AI agent pays only with an approval of the owner that names this very payment, is not older than 600 seconds and is not revoked, and only while the payments of the day stay within the owner's daily limit ([`hosts/claude-code/mandate.triel`](hosts/claude-code/mandate.triel)). In TRIEL each of these conditions is a prohibition of its own, and `triel check` gives, for the payment the agent is about to make, the decision of each of them: `BLOCK` or `ALLOW`.

Where an agent must wait for a human, which actions need the human's approval is a question of policy. The paper "I-HITL: Inalienable Human-in-the-Loop" ([arXiv:2610.35835v3](https://arxiv.org/abs/2610.35835v3)) leaves it aside: "policy determining what actions/messages are protected by a HITL gate is out of scope" (section II-B; the full reference and the license of the quotation: `hosts/claude-code/README.md`, section "The example: the approval of a payment"). A TRIEL specification can state that layer: which payments need an approval of the owner and when a payment is held.

The sections below list the areas for which this repository has worked examples, and say what each example shows. The examples are stylised: none of them is a full reading of a law or of a contract. Then come the parts with which a host puts the check in front of an agent, how the examples are checked, and what is proved, what is tested, and what is not guaranteed.

## Payments, conversions and spending mandates of AI agents

An agent that spends for its owner works under a mandate: what it must do by when, and what it must not do without the owner.

- [`examples/core/core_invoice_agent.triel`](examples/core/core_invoice_agent.triel): the agent must pay an invoice within three days, and otherwise the owner must pay it within two more days, which is not a breach. The agent must not pay when the value of the invoice in EUR exceeds the owner's limit and the owner has not approved the payment. A quote of that value older than one hour is not used, and the payment is then blocked unless the owner has approved it.
- [`examples/core/merchant_mandate.triel`](examples/core/merchant_mandate.triel): an agent that runs a shop. A price change of more than 20 percent, and a restock while the stock is above the reorder point, need the owner's approval; a campaign above the budget limit is never allowed; a breach of the price or the campaign rule notifies the owner. A price change of 35 percent without approval is blocked (`README.md`, section "Checking a trace: triel check").
- [`examples/core/merchant_low_stock.triel`](examples/core/merchant_low_stock.triel): after a low-stock alert the agent must prepare a restock within 4 hours; a missed deadline notifies the owner.
- [`examples/core/treasury_mandate.triel`](examples/core/treasury_mandate.triel): an agent keeps the euro balance of a company's treasury account by requesting conversions of pounds into euros. Ten prohibitions decide whether a prepared request may go out, among them: the mandate is in force, the operating window is open, only pounds into euros, no conversion while the balance is at or above its target, a size that is positive and within the limit per trade, a day's total within the daily limit, and limits that are in order.
- In the same example, a request above a threshold needs the company's approval of that very request, matched by its identifier; an approval reported for another request is an attempt to reuse it, a breach that notifies the company. A balance older than 5 minutes or a quote older than 30 seconds is not used, and the request is then blocked. The host adds up the day's total and gives it, since the conditions of the formal core compare values and do not compute them.

Checked by: the scenarios `invoice_*`, `mandate_*`, `low_stock_*` and `treasury_*` of [`examples/core/scenarios/`](examples/core/scenarios), for example `invoice_stale_quote`, `invoice_owner_fallback`, `mandate_price_over_limit`, `treasury_held_for_approval`, `treasury_approval_other_request` and `treasury_stale_quote`.

## Holding an agent's action until a human approves

[`hosts/claude-code/`](hosts/claude-code/README.md) is a gate for Claude Code: hooks that hold a call of an MCP tool unless `triel check --last` allows the action that the call maps to. Its example follows the setting of the I-HITL paper: an agent pays invoices from a wallet with a daily limit, and the code that raises the limit arrives in a mailbox the agent can read.

- The specification [`mandate.triel`](hosts/claude-code/mandate.triel) never allows raising the limit. It holds a payment that no standing approval of the owner names, whose approval is older than 600 seconds or revoked, that takes the total of the day over the daily limit, or whose payee is not on the owner's list.
- An approval names the whole input of one call, so it cannot be applied to another payment, and once that payment is executed the approval is spent.
- In the scripted run of [`hosts/claude-code/ihitl/`](hosts/claude-code/ihitl/README.md), without the gate every call reaches its server: the payment server receives the raise of the limit and all four payments. With the gate, raising the limit is held, the first invoice is paid, the next two are held by the daily limit, and the payment that a letter signed `owner` asks for is held by three rules: no approval, the daily limit, and a payee not on the list.
- The gate gives no channel of approval: approvals come into data of the host that the agent cannot write.

Checked by: the tests `test_the_example_c1_…` to `test_the_example_c11_midnight` and `test_the_example_scripted_agent_with_and_without_the_gate` of [`hosts/claude-code/test_gate.py`](hosts/claude-code/test_gate.py).

## A migration that must not fail, and trading faster than a human

[`examples/quantum_era/`](examples/quantum_era/README.md) holds two mandates of an agent that manages an owner's funds: a post-quantum migration, written for Bitcoin following the draft BIP 361 and for Ethereum following the draft EIP-8425, and a mandate of algorithmic trading.

- [`pq_migration_ethereum.triel`](examples/quantum_era/pq_migration_ethereum.triel) and [`pq_migration_bitcoin.triel`](examples/quantum_era/pq_migration_bitcoin.triel): the agent must report that every vulnerable fund is sent by a milestone, and that the migration is complete by a deadline set before the network stops accepting the old signatures, with a cure window of one hour. A migration goes only to the owner's safe addresses; a signature by an algorithm outside the list, or one the host has not found valid, is held; after the deadline trades and addresses for incoming funds are held, and the migration and the reports stay under the other rules; a client that enforces a retirement time or a phase B other than the mandate's holds trades and addresses too.
- [`algo_trading_mandate.triel`](examples/quantum_era/algo_trading_mandate.triel): the turnover and the net position of the day, this order included, within limits; at most a set number of trades a minute; an order above a threshold only with the desk's approval of that very order, at most 10 minutes old; market data older than 2 seconds hold the order; a halt by the desk holds trading for a day. The sums and the count are derived factors of version 2.6, computed by the evaluator from the trace.
- A trade is an action under both mandates; on one trace it is executed only when both allow it, and a trade that one of them holds is not executed, so it does not count in the sums of the other.

The facts of a signature, a balance or an approval come from the host; TRIEL does not check cryptography or the chain.

Checked by: the 78 scenarios of `migration_ethereum.py`, `migration_bitcoin.py`, `trading.py` and `joint.py`, run by [`examples/quantum_era/run.py`](examples/quantum_era/run.py), for example `eth_after_retirement_algorithms`, `btc_phase_b_rescue`, `turnover_day` and `joint_held_not_counted`.

## Nights of short lets capped by a city

[`examples/short_lets/`](examples/short_lets/README.md) holds the caps of two cities on the nights of short lets, for an agent that lets a flat on several platforms, with one trace per flat: London, after sections 25 to 25B of the Greater London Council (General Powers) Act 1973 as amended by the Deregulation Act 2015, and Paris, after the pages of the City of Paris. The rules are readings of these sources, which the README names.

- [`london_short_lets.triel`](examples/short_lets/london_short_lets.triel): without planning permission, a night of short use is held after 90 such nights in the calendar year, when the person letting is not liable to council tax for the flat, and under a direction under section 25B. A night of a stay of 90 nights or more is governed by none of them, and the evaluator gives no decision on it.
- [`paris_meuble_touristique.triel`](examples/short_lets/paris_meuble_touristique.triel): a night is held without registration, after 90 nights in the calendar year for a main residence, and for any other home without a change-of-use permit.
- The nights of every platform are counted together. The calendar year is a window of periods of 365 days: its periods are exact for 2027, but in the leap year 2028 a new period starts on 31 December, so after 90 nights from 2 October 2028 the night of 31 December 2028 is not held. The README names this gap of the language.

Checked by: the 24 scenarios of `london.py` and `paris.py`, run by [`examples/short_lets/run.py`](examples/short_lets/run.py), for example `l_two_platforms`, `l_long_stay_after_limit`, `p_new_year` and `l_leap_year_gap`.

## Notification deadlines set by regulation

[`examples/core/gdpr_art33_notification.triel`](examples/core/gdpr_art33_notification.triel) is a stylised reading of Article 33 of the GDPR: the controller must notify the supervisory authority within 72 hours of becoming aware of a personal data breach. A missed deadline is a breach that stays on record; a notification within the next 7 days cures it (`BREACHED … CURE FULFILLED`), and a cure window that passes without one is a second, final breach.

The 7 days are an assumption of the example, not a period of the article; the risk exception and the notification in phases are outside the example.

Checked by: the scenarios `gdpr_*`, for example `gdpr_notified_day_5` and `gdpr_notified_day_11`.

## Purpose of data use

[`examples/core/purpose_limitation_gate.triel`](examples/core/purpose_limitation_gate.triel) is a stylised reading of Articles 5(1)(b) and 8A of the UK GDPR, as a gate on the actions of an AI agent. The agent may transfer personal data only when one of three routes to a compatible new purpose is on record: the data subject's consent, a condition of Annex 2, or the controller's assessment. When all three are known to be false, a transfer is a breach that notifies a reviewer; when none is true and one is missing or stale, the transfer is blocked and is not a breach.

The controller writes the rule and determines compatibility; the specification only checks the transfers of the agent against what is on record.

Checked by: the scenarios `purpose_*`, for example `purpose_consented` and `purpose_no_route`.

## Audits of access to personal data

[`examples/core/data_tracker_audit.triel`](examples/core/data_tracker_audit.triel): a citizen gives an AI agent, the auditor, a mandate to check once a day the records of the processing of the citizen's data, as the example models the Data Tracker of Estonia, and to report to the citizen within 24 hours. In the model of the example, a consequence of the published description of the service and not a statement of its sources, a register that has not implemented the Data Tracker service shows no records there, so a missing record does not show that no query was made. The auditor must report even when it cannot tell whether every register has implemented the service: silence is a breach. A report that says "clean" while the coverage is unknown or incomplete, or while an unexpected query was found, is a breach, and the monitor blocks it; an honest report, which states that it is not clean (`states_clean == false`), is allowed, also when it reports findings, and a report that does not state whether it is clean is paused unless the coverage is stated complete and no unexpected query is stated. A report that says "clean" while the coverage is stated complete but the auditor has not stated whether an unexpected query was found is not a breach but is blocked: an unknown value pauses the report and is not read as a violation. The auditor must not read the content of the citizen's data.

The mandate, the organisations, registers, people, times and data of the example are invented: it states nothing about the real Data Tracker, which registers have implemented its service, or its interface, and it cites no law. The factors are stated by the auditor itself: the specification constrains its report given what it states, not the truth of what it states. A scenario records the report as sent, and its `MONITOR 2` line says what a host that enforces the specification would have done with it: a report that the monitor blocks would not have been sent and would not discharge the obligation to report, which then needs a later allowed report.

Checked by: the scenarios `tracker_clean_full_coverage`, `tracker_unknown_coverage_reported`, `tracker_unknown_coverage_clean`, `tracker_incomplete_coverage_clean`, `tracker_unexpected_query_clean`, `tracker_unknown_query_clean`, `tracker_no_claim_unknown_coverage`, `tracker_findings_reported`, `tracker_silence`, `tracker_report_at_deadline` and `tracker_read_content`.

## Sensors and stale readings

[`examples/core/sensor_overheat.triel`](examples/core/sensor_overheat.triel): when the overheat alarm of the drive motor of a robot arm goes off, the controller must stop the drive within 30 seconds, and a breach is escalated to the safety engineer. The arm must not move while the motor temperature is at or above the limit, and a reading older than 5 seconds is not used: when the sensor is silent or its reading is stale, the movement is blocked.

A condition held for longer than N seconds from an arbitrary moment cannot be written in the core: durations count from the alarm.

Checked by: the scenarios `sensor_*`, for example `sensor_silent`.

## Contract terms: deadlines, cures and penalties

- [`examples/delivery_agreement.triel`](examples/delivery_agreement.triel): the seller must deliver by a date; a breach carries a penalty of 5 percent of the order value, capped at 10000, notifies the buyer, and opens a cure period of 5 days. This example is parsed and accepted into the core; it has no scenario.
- [`examples/core/core_payment.triel`](examples/core/core_payment.triel): a payment of 1200 to the landlord within 10 days from 1 March, a payment before that window not counting; a penalty computed in the state of the breach and capped; a landlord who must not enter without notice.
- [`examples/core/core_fallback.triel`](examples/core/core_fallback.triel): when the first payment is missed, a second obligation, 1250 within 5 more days, comes into force instead of a breach.

Checked by: the scenarios `payment_*` and `fallback_*`, for example `payment_capped` and `fallback_taken`.

## Proofs of age and credentials

- [`examples/age_verification.triel`](examples/age_verification.triel): the applicant must submit a proof that their age is at least 18 by a date, and a missed deadline notifies the verifier and the obligation is reported as terminated. The age is declared hidden: the report does not depend on its value, and the proof itself is produced and checked outside TRIEL.
- [`examples/eudi/eudi_driving_license.triel`](examples/eudi/eudi_driving_license.triel): a policy for a driving-licence credential in the style of the EUDI Wallet: a proof of age, a restriction when vision correction is needed, and a verifier that must not accept a presentation when the validity of the licence is not given or is false. This example is parsed and accepted into the core; it has no scenario.

Checked by: the scenario `age_verification_breach`.

## Putting the check in front of an agent

A rule keeps an agent from an action only if the system that runs the agent, the host, calls `triel check --last` before the action, on every path by which the agent can take it, and holds the action unless the answer allows it ([`evaluator/README.md`](evaluator/README.md#calling-from-a-host), section "Calling from a host").

- An agent that uses TRIEL reads the skill [`.agents/skills/triel/SKILL.md`](.agents/skills/triel/SKILL.md): how to check an action before taking it, how to write rules given in words as a specification and test it, and how to read the report.
- [`parser/triel_host.py`](parser/README.md) builds the trace from the records that the host gives it; the host takes them from its own records, never from what the agent says.
- Exit code 0 is not enough. `judge` of `parser/triel_host.py` checks the answer of `triel check --last --json` and returns the reasons to hold the action; the action goes on only when that list is empty.
- `decide_next`, `admit` and `settle` decide one action at a time: for a host that calls all three under one lock and keeps the record they return (`evaluator/README.md`, section "Calling from a host"), they keep in code the rule that the history holds executed actions only, and while an allowed action waits for its outcome, every action is held.
- The gate for Claude Code of the section above builds its trace with `decide` and leaves the check of the answer to `judge`; it keeps one action at a time with its own records under a lock, not with `decide_next`, `admit` and `settle`.

Checked by: the tests of [`parser/test_host.py`](parser/test_host.py), for example `test_judge_composite_prohibitions_hold_on_any_code` and `test_turn_settle_takes_only_the_outcome_of_the_action_that_waits`, and of `hosts/claude-code/test_gate.py`.

## How the examples are checked

On every push to `main`, CI ([`.github/workflows/`](.github/workflows)):

- parses every example under `examples/` against the grammar, with an ambiguity check (`parse-examples.yml`); the specification of the gate for Claude Code, `hosts/claude-code/mandate.triel`, is parsed and translated by the tests of the gate (`evaluator.yml`);
- compares the list of examples that the translator accepts into the core with [`examples/core/classification.expected`](examples/core/classification.expected) (`evaluator.yml`);
- runs every scenario of [`examples/core/scenarios/`](examples/core/scenarios) and compares its report with the expected report (`evaluator.yml`);
- runs the scenarios of the worked examples of [`examples/quantum_era/`](examples/quantum_era/README.md), each with the outcome written for every action and obligation (`evaluator.yml`);
- runs the scenarios of the worked example of [`examples/short_lets/`](examples/short_lets/README.md), each with the outcome written for every night (`evaluator.yml`);
- runs the tests of the library of a host and of the gate for Claude Code, its example and the scripted run included (`evaluator.yml`).

The expected reports were derived by hand from the text of the specifications; [`examples/core/README.md`](examples/core/README.md) states which of them were committed before the evaluator was run on them. The conformance suite [`examples/core/conformance/`](examples/core/conformance/README.md) lists every scenario with its specification and expected report, and a runner compares the reports of any implementation with them. Passing it means agreement with the reference evaluator on these traces; it does not mean conformance to the Specification.

## Where the guarantee begins and ends

**Proved.**

- The semantics of the core of TRIEL is formalised in Isabelle/HOL ([`formal/core`](formal/core/CORE.md)).
- Every verdict and every decision of a monitor in a report is computed by code that Isabelle exports from these theories (`evaluator/generated/TRIEL.hs`), and CI checks that the committed code is exactly the exported code. Trusted beyond the proofs (`formal/core/CORE.md`, section 10.6): Isabelle's code generator and GHC; the translator, with the reference grammar and the library lark; the reading of the input and the printing of the report in `evaluator/Main.hs`; the conversion of scenarios in `parser/triel_eval.py`; and `triel check`, which reads a trace in JSON, converts the report to JSON and takes its exit code from the lines of the report. The theorems are about strings of ASCII characters: a string or a name with another character, in a trace or in a specification, is outside the type they are proved for.
- Among the proved properties: on the trace in which every action that the monitor of a prohibition blocks is replaced by an entry without an action, that prohibition is not breached (`enforce_sound`); and a decision once made does not change when entries are added to the trace, unless the longer trace is rejected.
- The number of proved statements is printed by `python3 artifact/count_statements.py formal/core/*.thy`.

**Tested, not proved.**

- The translator from the text of a specification to the core, the reading of the trace and the printing of the report are checked by tests.
- The corpus of the translator ([`parser/corpus/`](parser/corpus/README.md)) lists specifications with the result their translation must have, and counts what the corpus catches and what it does not.
- The library of a host (`parser/triel_host.py`, `judge` and the decision of one action at a time included), the gate for Claude Code and the host module of its example are checked by tests: the tests check their code, not that a host runs it before every action.

**Not guaranteed.**

- That the specification says what its author meant. Neither the acceptance of a specification by the translator nor passing scenarios show it; turning a requirement in words into TRIEL remains a task of human judgment, checked by scenarios written for each rule and by a reading of the specification.
- That the trace is true. Whoever records the times, the events and the values is responsible for them; nothing in this repository checks that they are true.
- That a blocked action is not taken. `triel check` stops nothing: the system that runs the agent must call it before the action and hold the action back on any exit code other than 0. `judge` does not check the other duties of the host: that the check is made before the action on every path, that the host builds the trace from its own records, and that the history holds executed actions only.
- For the gate for Claude Code: the guarantee holds only while the configuration of the host keeps the agent from changing the gate, its state, the specification and the data of the host. The ways around the gate, such as the built-in tools of Claude Code or another server that reaches the same backend, are closed only by that configuration. The guarantee of freshness and of the time of the action is for the moment of the check, and does not hold if the call waits for a permission prompt between the check and its execution. The gate decides on each call by itself, so the suppression and reordering of sequences of calls are not closed.

**What the report depends on.** The evaluator takes the specification and the list of entries of the trace, each with its data, its time and its event, and returns the report. The moment of the check is part of that input: a host writes the action as the last entry, at the time of the decision, and the monitor reads the state of the entry before the action, which must give the data at that time. Whether the report is right about the world depends on the trace and on the specification, as stated above.
