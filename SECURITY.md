# Security policy

## How to report

Report a vulnerability privately: open the tab "Security and quality" of this repository and press "Report a vulnerability" ([the form](https://github.com/triel-lang/grammar/security/advisories/new)). Please do not describe it in a public issue. If the form is not available to you, open an [issue](https://github.com/triel-lang/grammar/issues) that asks for a private channel and says nothing else.

Check first that the problem is there on the latest commit of `main` (a secret is the exception, see below). Say which commit you used, with the versions of Python and, for the gate, of Claude Code, and give the smallest input that shows the problem: the specification, the trace or the events of the gate, the command, the output you got, and the output you expected with the sentence of the documentation that says so. A fix or a test that you send for inclusion is a contribution, under the terms of [CONTRIBUTING.md](CONTRIBUTING.md).

## What is a vulnerability here

TRIEL decides whether an action may be taken now, and a host relies on the decision. The worst error is one that lets through what should be held. Outside the limits that the documentation states (the next section), each of these is a vulnerability:

- the evaluator or `triel check` answers `ALLOW` for an action that the monitor of a prohibition must block by [`formal/core/CORE.md`](formal/core/CORE.md), also through an error of the translator, for instance while the condition of the prohibition is undefined because a fact is absent;
- the translator accepts a specification that it must reject, for instance one with a hidden character (section 10.6 of [`formal/core/CORE.md`](formal/core/CORE.md)), or the evaluator or `triel check` decides on a trace that it must reject, for instance one whose times decrease;
- the gate of [`hosts/claude-code`](hosts/claude-code/README.md) lets through a call that it must hold, also when the evaluator hangs or fails; records as not executed a call that was executed, when neither the configuration (`atomic`), the host module, the operator nor the event `PermissionDenied` of Claude Code told it so; or, with the host module `host_example.py`, lets one approval allow two calls;
- an input chosen by the agent changes the specification, or changes the history, the approvals or the state of the gate in a way that [`hosts/claude-code/README.md`](hosts/claude-code/README.md) does not describe, or makes the gate run code that the operator did not install;
- a wheel built by the workflow `release.yml` is not built from the commit and the files that its `PROVENANCE.json` names ([`packaging/README.md`](packaging/README.md));
- a secret, such as a token or a key, stands in the repository, in its history or in a log of its CI. Do not use the secret and do not copy it into the report: say where it stands. The maintainer then revokes it, or asks its owner to; the history is not rewritten.

Any other error, such as a call that is held when it should be allowed, a wrong verdict on a norm, a report that does not print, or an evaluator that does not end, when nothing is let through, is an ordinary bug: open an [issue](https://github.com/triel-lang/grammar/issues).

## What is not

- The limits that the documentation states, wherever it states them, among them the sections "What the proof covers, and what it does not" and "Calling from a host" of [`evaluator/README.md`](evaluator/README.md), the sections "The outcome of a call", "What the agent must not be able to change" and "What remains" of [`hosts/claude-code/README.md`](hosts/claude-code/README.md), and the section "What stays outside, and what it costs" of [`hosts/claude-code/desktop/README.md`](hosts/claude-code/desktop/README.md). If a limit is worse than the text says, report it.
- A wrong fact given by the host, a wrong time among them, unless the documentation says that it is rejected or holds the call. TRIEL decides on the facts it is given.
- The specifications of `examples/`, which are stylised: a rule of an example that differs from the law is an ordinary issue.
- A vulnerability of a dependency or of Claude Code: report it to its maintainers. If it lets through here what should be held, tell us too, privately as above, so that the documentation can name it or require a fixed version.

## Which versions

Reports are taken for the branch `main` as it is now, and for a secret wherever it stands. Fixes are made on `main` only: earlier commits, tags and wheels are not changed.

No package of this project is published on PyPI or on another registry. A package there with the name of this project is not ours.

## What to expect

The maintainer aims to confirm that a report has arrived within 3 working days, and to give a first assessment of it within 14 days. These are aims, and no date is promised for a fix. If no confirmation comes, please write again, or open an issue that asks for a private channel.

Please keep the report private until a fix or an advisory is published or the report is closed, but no longer than 90 days after your first report of the problem. The 90 days run even if no confirmation came, and a later message about the same problem does not restart them; a report of a substantially new problem has 90 days of its own. This is a request, not a condition: when the 90 days are over, you publish as you see fit, whether there is a fix or not. If you know that the vulnerability is already being exploited, say so in the report; this request does not keep you from warning those affected.

A confirmed vulnerability is fixed on `main`, with a test that fails without the fix where a test can show it, or is stated in the documentation as a limit where it cannot be fixed. Then an advisory is published, which names you if you wish. A report that is not confirmed is closed with the reason. There is no bounty.

Test only on your own installation.
