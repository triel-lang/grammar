"""Tests of triel check (parser/triel.py).

Run from the repository root:  python3 -m pytest parser/test_triel_check.py
The tests that run the evaluator need the evaluator binary (see
parser/triel_eval.py); they are skipped when it is not built.
With TRIEL_REQUIRE_EVALUATOR=1 in the environment they fail instead.

Most tests call the command in this process, with the translation of each
specification computed once; the tests of the exit codes run it as a program.
"""
import functools
import json
import os
import random
import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent))
import triel  # noqa: E402
import triel_to_core  # noqa: E402
from triel_eval import default_evaluator, find_spec, read_scenario, read_sexp, scenario_input  # noqa: E402
from triel_to_core import sexp, translate  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
TRIEL = str(REPO / "parser" / "triel.py")
SCENARIOS = sorted((REPO / "examples/core/scenarios").glob("*.scn"))
IDS = [s.stem for s in SCENARIOS]
MANDATE = "examples/core/merchant_mandate.triel"


def needs_evaluator(test):
    if os.path.exists(default_evaluator()):
        return test
    if os.environ.get("TRIEL_REQUIRE_EVALUATOR") != "1":
        return pytest.mark.skip(reason="evaluator not built")(test)

    @functools.wraps(test)
    def fails(*args, **kwargs):
        pytest.fail("evaluator not built: %s (TRIEL_REQUIRE_EVALUATOR=1)" % default_evaluator())
    return fails


@pytest.fixture(autouse=True)
def translate_once(monkeypatch):
    monkeypatch.setattr(triel, "translate", _translate)


@functools.lru_cache(maxsize=None)
def _translate(text):
    return translate(text)


def spec_of(scn: Path) -> str:
    named, _ = scenario_input(read_sexp(scn.read_text(encoding="utf-8")))
    return str(find_spec(named).relative_to(REPO))


def expected(scn: Path):
    return scn.with_suffix(".expected").read_text(encoding="utf-8").splitlines()


def check(capsys, *args):
    """triel check in this process: exit code, standard output, standard error."""
    code = triel.main(["check", *map(str, args)])
    out = capsys.readouterr()
    return code, out.out, out.err


def program(*args, **kw):
    """triel check as a program, from the root of the repository."""
    return subprocess.run([sys.executable, TRIEL, "check", *map(str, args)],
                          capture_output=True, text=True, encoding="utf-8", cwd=REPO, **kw)


# The exit code of every scenario, without and with --last, written from the
# .expected files and the number of entries of the .scn files, independently of
# parser/triel.py: 4 if a line rejects the trace; then 3 if a MONITOR line (with
# --last: the decisions at the last entry) has BLOCK; then, without --last, 6 if
# a TERM line has BREACHED or ELSE BREACHED after its colon, a composite line
# STATUS VIOLATED or an invariant F, and with --last 5 if no monitor decided on
# the last entry; otherwise 0.
CODES = {
    "age_verification_breach": (6, 5), "commitment_boundary": (6, 5),
    "commitment_missing_data": (6, 5), "commitment_pending": (6, 5), "commitment_rejected": (4, 4),
    "conditional_cancelled": (0, 5), "conditional_elif": (0, 5), "conditional_express": (0, 5),
    "conditional_undefined": (0, 5), "deadline_cure_failed": (3, 3),
    "deadline_cure_ill_typed": (4, 4), "deadline_cure_ok": (6, 0),
    "deadline_cure_time_order": (4, 4), "fallback_breached": (6, 5), "fallback_on_time": (0, 5),
    "fallback_order_equal": (4, 4), "fallback_order_ok": (0, 5), "fallback_order_rejected": (4, 4),
    "fallback_pending": (0, 5), "fallback_taken": (0, 5), "gdpr_data_subjects_only": (6, 5),
    "gdpr_no_notification": (6, 5), "gdpr_notified_48h": (0, 5), "gdpr_notified_at_72h": (0, 5),
    "gdpr_notified_day_11": (6, 5), "gdpr_notified_day_5": (6, 5), "hidden_invalid_proof": (3, 3),
    "hidden_valid": (0, 0), "hidden_value_ignored": (0, 0), "hidden_visible_ill_typed": (4, 4),
    "invoice_approval_missing": (3, 3), "invoice_approved": (0, 0), "invoice_over_limit": (3, 3),
    "invoice_owner_fallback": (0, 5), "invoice_owner_late": (6, 5), "invoice_stale_quote": (3, 3),
    "invoice_within_limit": (0, 0), "low_stock_at_deadline": (0, 5),
    "low_stock_known_at_deadline": (0, 5), "low_stock_late_restock": (6, 5),
    "low_stock_missed": (6, 5), "low_stock_restocked": (0, 5),
    "mandate_budget_limit_absent": (3, 3), "mandate_budget_limit_zero": (6, 5),
    "mandate_campaign_at_limit": (0, 0), "mandate_campaign_budget": (3, 3),
    "mandate_price_approval_cleared": (3, 3), "mandate_price_approval_missing": (3, 3),
    "mandate_price_approved": (0, 0), "mandate_price_at_limit": (0, 0),
    "mandate_price_decrease_signed": (0, 0), "mandate_price_over_limit": (3, 3),
    "mandate_price_within_limit": (0, 0), "mandate_price_within_limit_no_approval": (0, 0),
    "mandate_restock_approved_fresh": (0, 0), "mandate_restock_at_reorder_point": (0, 0),
    "mandate_restock_fresh_low": (0, 0), "mandate_restock_max_age": (0, 0),
    "mandate_restock_max_age_passed": (3, 3), "mandate_restock_not_needed": (3, 3),
    "mandate_restock_stale": (3, 3), "mandate_restock_stale_approved": (0, 0),
    "mandate_restock_stale_no_approval": (3, 3), "mandate_two_changes": (3, 3),
    "numbers_breach": (3, 5), "numbers_exact": (6, 0), "numbers_ill_typed": (4, 4),
    "payment_capped": (3, 5), "payment_cured": (6, 5), "payment_negative": (3, 3),
    "payment_undefined": (3, 5), "prohibition_handler_breach": (3, 3), "purpose_consented": (0, 0),
    "purpose_no_route": (3, 3), "purpose_not_on_record": (3, 3),
    "purpose_stale_assessment": (3, 3), "readings_guard_after_pay": (6, 5),
    "readings_guard_at_pay": (0, 5), "readings_guard_at_pay_leak": (6, 5),
    "readings_leak_then_pay": (6, 5), "readings_or_pay_leak": (6, 5), "sensor_at_limit": (3, 5),
    "sensor_escalation_missed": (6, 5), "sensor_escalation_window": (6, 5),
    "sensor_handled": (0, 0), "sensor_max_age_boundary": (0, 0), "sensor_never_false": (0, 5),
    "sensor_not_stopped": (3, 5), "sensor_silent": (3, 5), "sensor_stale": (3, 3),
    "sensor_stop_at_deadline": (0, 5), "sequence_one_payment": (0, 5), "sequence_polarity": (6, 5),
    "sequence_prohibition_violated": (6, 5), "sequence_two_payments": (0, 5),
    "sequence_violation_not_last": (6, 5), "sequence_violation_then_done": (6, 5),
    "stale_block_fresh_breach": (3, 3), "stale_block_undefined_guard": (3, 5),
    "tracker_clean_full_coverage": (0, 0), "tracker_findings_reported": (0, 0),
    "tracker_incomplete_coverage_clean": (3, 3), "tracker_no_claim_unknown_coverage": (3, 3),
    "tracker_read_content": (3, 0), "tracker_report_at_deadline": (0, 0),
    "tracker_silence": (6, 5), "tracker_unexpected_query_clean": (3, 3),
    "tracker_unknown_coverage_clean": (3, 3), "tracker_unknown_coverage_reported": (0, 0),
    "tracker_unknown_query_clean": (3, 3),
    "treasury_amount_negative": (3, 3), "treasury_approval_cleared": (3, 3),
    "treasury_approval_other_request": (3, 3), "treasury_approval_reused": (3, 3),
    "treasury_approved": (0, 0), "treasury_at_threshold": (0, 0), "treasury_auto": (0, 0),
    "treasury_balance_missing": (3, 3), "treasury_balance_no_arrival": (3, 3),
    "treasury_balance_stale": (3, 3), "treasury_day_at_limit": (0, 0), "treasury_day_limit": (3, 3),
    "treasury_day_total_below_amount": (3, 3), "treasury_held_for_approval": (3, 3),
    "treasury_id_empty": (3, 3), "treasury_id_missing": (3, 3), "treasury_limit_missing": (3, 3),
    "treasury_limits_unordered": (3, 3), "treasury_mandate_inactive": (3, 3),
    "treasury_not_needed": (3, 3), "treasury_quote_at_max_age": (0, 0),
    "treasury_stale_quote": (3, 3), "treasury_trade_at_limit": (0, 0),
    "treasury_trade_limit": (3, 3), "treasury_window_closed": (3, 3),
    "treasury_wrong_direction": (3, 3),
    "unless_records_cancelled": (0, 5), "unless_records_completed": (0, 5),
}


SCN = REPO / "examples/core/scenarios"

needs_sh = pytest.mark.skipif(os.name == "nt", reason="the stub evaluator is a shell script")


def stub(tmp_path, lines, last_line=None):
    """An evaluator that prints the given lines whatever its input, and with
    --last also last_line: for reports that no scenario of the repository has."""
    f = tmp_path / "stub-evaluator"
    script = ["#!/bin/sh", "cat > /dev/null"] + [f"echo '{line}'" for line in lines]
    if last_line is not None:
        script.append(f"[ \"$1\" = --last ] && echo '{last_line}'")
    f.write_text("\n".join(script + ["exit 0"]) + "\n", encoding="utf-8")
    f.chmod(0o755)
    return f


def run_report(*lines):
    """The lines of a stub report, after the three lines with which run begins
    a report on a trace it does not reject."""
    return ["ACTIVATION OK", "BLOCK OK", "TYPES OK", *lines]


# --- The .scn scenario in JSON, written independently of parser/triel.py --------

def json_value(v):
    tag = str(v[0])
    if tag == "bool":
        return {"bool": v[1] == "true"}
    if tag == "int":
        return {"int": int(v[1])}
    if tag == "record":
        return {"record": json_fields(v[1:])}
    return {tag: str(v[1])}  # dec, str, time


def json_fields(fs):
    return {str(f[0]): json_value(f[1]) for f in fs}


def json_action(a):
    if not isinstance(a, list):
        return str(a)
    return {"name": str(a[0]),
            "args": [{"name": str(x[1])} if x[0] == "name" else json_value(x) for x in a[1:]]}


def json_event(e):
    if e[0] in ("activate", "tick"):
        return {"kind": str(e[0])}
    if e[0] == "arrive":
        return {"kind": "arrive", "factor": str(e[1])}
    return {"kind": "act", "subject": str(e[1]), "action": json_action(e[2]), "polarity": str(e[3])}


def scn_to_json(text: str) -> str:
    scn = read_sexp(text)
    return json.dumps({
        "scenario": str(scn[1]),
        "spec": str(scn[2][1]),
        "entries": [{"time": str(e[1]), "event": json_event(e[2]), "data": json_fields(e[3][1:])}
                    for e in scn[3:]],
    }, ensure_ascii=False, indent=2)


# --- One string in the two forms ----------------------------------------------------
#
# A string of the data is the same string in a .scn file and in JSON: a character
# that the file cannot hold as it is, or an escape that does not exist, is an error.

PAYEE = '''SPECIFICATION payee VERSION 1.0.0
SUBJECTS { agent : SYSTEM }
TERMS { agent MUST_NOT pay WHEN payee == "m\u0430llory" OR payee == "a\\nb" OR payee == "a\\n\\nb" }
FACTORS { payee : String METADATA }
INVARIANTS { i : ALWAYS(true) }
'''


def payee_scn(spec, *literals):
    """The scenario with a tick and the action for each string, given as written in a .scn file."""
    entries = "".join(f' (entry "2026-01-01T00:00:00Z" {event} (data (payee (str "{literal}"))))\n'
                      for literal in literals for event in ("(tick)", "(act agent pay may)"))
    return (f'(scenario payee (spec "{spec.as_posix()}")\n'
            f' (entry "2026-01-01T00:00:00Z" (activate) (data))\n{entries})\n')


def payee_json(spec, *strings):
    entries = [{"time": "2026-01-01T00:00:00Z", "event": {"kind": "activate"}, "data": {}}]
    entries += [{"time": "2026-01-01T00:00:00Z", "event": event, "data": {"payee": {"str": s}}} for s in strings
                for event in ({"kind": "tick"},
                              {"kind": "act", "subject": "agent", "action": "pay", "polarity": "may"})]
    return json.dumps({"scenario": "payee", "spec": spec.as_posix(), "entries": entries}, ensure_ascii=False)


@pytest.fixture
def payee(tmp_path, capsys):
    """check of a trace given as text, the bytes of the file as they are: the code, the
    report and the lines on standard error without the name of the file."""
    spec = tmp_path / "payee.triel"
    spec.write_text(PAYEE, encoding="utf-8")

    def run(text, *options):
        trace = tmp_path / "trace"
        trace.write_bytes(text.encode("utf-8"))
        code, out, err = check(capsys, spec, trace, *options)
        return code, out, err.replace(f"{trace}: ", "")
    run.spec = spec
    return run


@needs_evaluator
def test_a_cr_alone_in_a_string_is_refused_as_in_json(payee):
    """A CR alone was once read as a line end: a string with it was another string,
    here the one that the prohibition names, and elsewhere one that it does not name."""
    refused = (1, "", "entry 1: payee has the hidden character U+000D at character 2 of the string\n")
    assert payee(payee_json(payee.spec, "a\rb"), "--last") == refused
    assert payee(payee_scn(payee.spec, "a\rb"), "--last") == refused
    assert payee(payee_scn(payee.spec, "a\rb").replace("\n", "\r\n"), "--last") == refused


@needs_evaluator
@pytest.mark.parametrize("end", ["\n", "\r\n"])
def test_a_line_end_in_a_string_is_lf(end, payee):
    text = payee_scn(payee.spec, "a\nb", "m\u0430llory", "a b").replace("\n", end)
    code, out, err = payee(text)
    assert (code, err) == (3, "")
    assert "MONITOR 1 : ENTRY 2 BLOCK ENTRY 4 BLOCK ENTRY 6 ALLOW" in out.splitlines()


CR_BEFORE_A_LINE_END = (": U+000D before a line end in a string: CR LF is read as LF, "
                        "and a string with CR LF in it is written in JSON\n")


@needs_evaluator
@pytest.mark.parametrize("literal, line", [
    ("a\r\r\nb", 3), ("a\r\\nb", 3), ("a\n\r\\nb", 4), ("a\r\r\r\nb", 3), ("a\r\r\n\r\r\nb", 3), ("bob\r\\n", 3)])
def test_a_cr_before_a_line_end_in_a_string_is_an_error(literal, line, payee):
    """CR CR LF was read as CR LF, which no check takes for a hidden character: the
    string was another one than "a\\nb", and the prohibition did not apply. A file with
    the line ends of Windows that is written in the text mode once more has CR CR LF."""
    assert payee(payee_scn(payee.spec, literal), "--last") == (1, "", f"line {line}" + CR_BEFORE_A_LINE_END)
    # Also where no condition reads the string, and in the line ends of Windows.
    text = payee_scn(payee.spec, "bob").replace('(payee (str "bob"))', f'(note (str "{literal}")) (payee (str "bob"))')
    assert payee(text, "--last") == (1, "", f"line {line}" + CR_BEFORE_A_LINE_END)
    windows = payee_scn(payee.spec, "bob", "a\nb").replace("\n", "\r\n")
    assert payee(windows, "--last")[0] == 3
    assert payee(windows.replace("\r\n", "\r\r\n"), "--last") == (1, "", "line 5" + CR_BEFORE_A_LINE_END)


@needs_evaluator
@pytest.mark.parametrize("literal", ["a\r\nb", "a\nb", "a\\nb", "a\r\n\r\nb", "a\r\n\\nb", "a\\n\r\nb"])
def test_the_line_ends_that_a_string_can_have(literal, payee):
    code, out, err = payee(payee_scn(payee.spec, literal), "--last")
    assert (code, err) == (3, "") and out.endswith("BLOCK\n")


@needs_evaluator
def test_a_string_with_cr_lf_of_a_specification(payee):
    """A specification can name such a string, and a trace in JSON can have it."""
    payee.spec.write_text(PAYEE.replace('"a\\nb"', '"a\\u000D\\nb"'), encoding="utf-8")
    for string, code in (("a\r\nb", 3), ("a\nb", 0), ("bob", 0)):
        assert payee(payee_json(payee.spec, string), "--last")[0::2] == (code, "")
    assert payee(payee_scn(payee.spec, "a\nb"), "--last")[0::2] == (0, "")


@pytest.mark.parametrize("literal", ["m\\u0430llory", "m\\\u0430llory", "a\\\nb", "a\\rb", "a\\/b", "\\x41"])
def test_a_character_that_no_escape_has_is_an_error(literal, payee):
    code, out, err = payee(payee_scn(payee.spec, literal), "--last")
    assert (code, out) == (1, "") and re.match(r"line 3: \\.* is not an escape: ", err), err


@needs_evaluator
def test_one_string_in_a_scn_file_and_in_json_has_one_answer(payee, tmp_path):
    """Strings of any characters, each written in both forms: the entries are the same,
    and so are the code, the report and the refusals. The seed is fixed."""
    rng = random.Random(1)
    alphabet = list("ab \n\t\"\\;()nturx0/'") + ["\r", "\r\n", "\0", "\x85", "\u0430", "\u200b", "\u2028", "\ufeff", "\U0001f600"]
    strings, with_cr_lf = ["m\u0430llory", "a\nb"], ["a\r\nb"]
    while len(strings) < 400:
        s = "".join(rng.choice(alphabet) for _ in range(rng.randrange(9)))
        (with_cr_lf if "\r\n" in s else strings).append(s)

    def literal(s):
        """s as written in a .scn file, a character with an escape in one of its forms."""
        forms = {"\n": ["\n", "\\n"], "\t": ["\t", "\\t"], '"': ['\\"'], "\\": ["\\\\"]}
        return "".join(rng.choice(forms.get(c, [c])) for c in s)
    written = [literal(s) for s in strings]
    files = {}
    for name, text in (("scn", payee_scn(payee.spec, *written)),
                       ("json", payee_json(payee.spec, *strings)),
                       ("crlf", payee_scn(payee.spec, *written).replace("\n", "\r\n"))):
        files[name] = text
        (tmp_path / name).write_bytes(text.encode("utf-8"))
    read_back = {name: scenario_input(triel.read_trace(read_scenario(tmp_path / name))) for name in files}
    assert [e[3][1][1][1] for e in read_back["scn"][1][2::2]] == strings
    assert read_back["scn"] == read_back["json"] == read_back["crlf"]
    answers = {name: payee(text) for name, text in files.items()}
    assert answers["scn"] == answers["json"] == answers["crlf"] and answers["scn"][0] == 1
    # A .scn file has no form for CR LF: each way to write one is an error, and JSON has it.
    assert len(with_cr_lf) > 50
    for s in with_cr_lf:
        for form in ("\r\r\n", "\r\\n"):
            code, out, err = payee(payee_scn(payee.spec, form.join(map(literal, s.split("\r\n")))))
            assert (code, out) == (1, "") and err.endswith(CR_BEFORE_A_LINE_END), (s, form)
    in_json = scenario_input(triel.read_trace(payee_json(payee.spec, *with_cr_lf)))
    assert [e[3][1][1][1] for e in in_json[1][2::2]] == with_cr_lf
    # The strings without a hidden character, so that the evaluator answers.
    plain = [k for k, s in enumerate(strings) if not triel_to_core.hidden_fault(s)]
    scn = payee(payee_scn(payee.spec, *(written[k] for k in plain)))
    assert scn == payee(payee_json(payee.spec, *(strings[k] for k in plain))) and scn[0] == 3


# --- Every scenario -------------------------------------------------------------

@needs_evaluator
@pytest.mark.parametrize("scn", SCENARIOS, ids=IDS)
def test_text_is_the_expected_report(scn, capsys):
    code, out, err = check(capsys, spec_of(scn), scn)
    assert out.splitlines() == expected(scn), err
    assert code == CODES[scn.stem][0]


@needs_evaluator
@pytest.mark.parametrize("scn", SCENARIOS, ids=IDS)
def test_json_converts_back_to_the_expected_report(scn, capsys):
    code, out, err = check(capsys, spec_of(scn), scn, "--json")
    objs = json.loads(out)
    assert isinstance(objs, list) and all(isinstance(o, dict) for o in objs)
    assert [triel.report_line(o) for o in objs] == expected(scn), err
    assert code == CODES[scn.stem][0]


@needs_evaluator
@pytest.mark.parametrize("scn", SCENARIOS, ids=IDS)
def test_json_trace_gives_the_same_report(scn, tmp_path, capsys):
    text = scn.read_text(encoding="utf-8")
    trace = tmp_path / (scn.stem + ".json")
    trace.write_text(scn_to_json(text), encoding="utf-8")
    # The evaluator gets the same input from both forms.
    assert sexp(scenario_input(triel.read_trace(trace.read_text(encoding="utf-8")))) \
        == sexp(scenario_input(read_sexp(text)))
    code, out, err = check(capsys, spec_of(scn), trace)
    assert out.splitlines() == expected(scn), err
    code_json, out_json, _ = check(capsys, spec_of(scn), trace, "--json")
    assert [triel.report_line(o) for o in json.loads(out_json)] == expected(scn)
    assert code == code_json == CODES[scn.stem][0]


@needs_evaluator
@pytest.mark.parametrize("scn", SCENARIOS, ids=IDS)
def test_last_line_selects_the_decisions_at_the_last_entry(scn, capsys):
    code, out, err = check(capsys, spec_of(scn), scn, "--last")
    lines = out.splitlines()
    assert lines[:-1] == expected(scn), err
    j = len(read_sexp(scn.read_text(encoding="utf-8"))) - 4
    ds = [(m["term"], d["decision"]) for m in map(triel.report_json, expected(scn))
          if m["line"] == "MONITOR" for d in m["decisions"] if d["entry"] == j]
    assert lines[-1] == f"LAST ENTRY {j} :" + ("".join(f" MONITOR {i} {d}" for i, d in ds)
                                               or " NO DECISION")
    assert code == CODES[scn.stem][1]


def test_the_table_has_every_scenario():
    assert sorted(CODES) == IDS


# --- --last on chosen scenarios ---------------------------------------------------


@needs_evaluator
def test_last_allowed(capsys):
    code, out, _ = check(capsys, MANDATE, SCN / "mandate_campaign_at_limit.scn", "--last")
    assert out.splitlines()[-1] == "LAST ENTRY 2 : MONITOR 4 ALLOW" and code == 0


@needs_evaluator
def test_last_blocked(capsys):
    code, out, _ = check(capsys, MANDATE, SCN / "mandate_campaign_budget.scn", "--last")
    assert out.splitlines()[-1] == "LAST ENTRY 4 : MONITOR 4 BLOCK" and code == 3
    code, out, _ = check(capsys, MANDATE, SCN / "mandate_campaign_budget.scn", "--last", "--json")
    assert json.loads(out)[-1] == {"line": "LAST", "entry": 4,
                                   "decisions": [{"term": 4, "decision": "BLOCK"}]} and code == 3


@needs_evaluator
def test_last_no_decision_on_a_tick(capsys):
    code, out, _ = check(capsys, MANDATE, SCN / "mandate_budget_limit_zero.scn", "--last")
    assert out.splitlines()[-1] == "LAST ENTRY 1 : NO DECISION" and code == 5


@needs_evaluator
def test_last_no_decision_on_a_nested_prohibition(capsys):
    """The leak violates a composite term, whose prohibition has no monitor."""
    scn = SCN / "sequence_prohibition_violated.scn"
    code, out, _ = check(capsys, "examples/core/core_sequence.triel", scn, "--last")
    lines = out.splitlines()
    assert "TERM 1 COMPOSITE : DONE NO INTERRUPTED NO VIOLATED YES STATUS VIOLATED ENTRY 2" in lines
    assert lines[-1] == "LAST ENTRY 2 : NO DECISION" and code == 5
    code, _, _ = check(capsys, "examples/core/core_sequence.triel", scn)
    assert code == 6


def campaign(*budgets):
    """A trace of merchant_mandate in JSON: one campaign per budget."""
    entries = [{"time": "2026-11-10T09:00:00Z", "event": {"kind": "activate"},
                "data": {"budget_limit": {"dec": "5000.00"}, "reorder_point": {"int": 10}}}]
    for k, b in enumerate(budgets):
        data = {"budget_limit": {"dec": "5000.00"}, "reorder_point": {"int": 10},
                "campaign_budget": {"dec": b}}
        entries += [{"time": f"2026-11-10T09:{20 + k:02d}:00Z", "event": {"kind": "tick"}, "data": data},
                    {"time": f"2026-11-10T09:{20 + k:02d}:01Z",
                     "event": {"kind": "act", "subject": "agent", "action": "apply_campaign",
                               "polarity": "must_not"}, "data": data}]
    return json.dumps({"scenario": "campaigns", "spec": MANDATE, "entries": entries})


def with_tick(trace: str, time: str) -> str:
    """The JSON trace with a tick appended, with the data of its last entry."""
    x = json.loads(trace)
    x["entries"].append({"time": time, "event": {"kind": "tick"}, "data": x["entries"][-1]["data"]})
    return json.dumps(x)


@needs_evaluator
def test_last_no_decision_on_a_tick_after_a_block(tmp_path, capsys):
    trace = tmp_path / "campaign_then_tick.json"
    trace.write_text(with_tick(campaign("7500.00"), "2026-11-10T09:20:02Z"), encoding="utf-8")
    code, out, _ = check(capsys, MANDATE, trace)
    assert "MONITOR 4 : ENTRY 2 BLOCK" in out.splitlines() and code == 3
    code, out, _ = check(capsys, MANDATE, trace, "--last")
    assert out.splitlines()[-1] == "LAST ENTRY 3 : NO DECISION" and code == 5


@needs_evaluator
def test_last_no_decision_on_the_activation_entry_alone(tmp_path, capsys):
    trace = tmp_path / "activation.json"
    trace.write_text(campaign(), encoding="utf-8")
    code, out, _ = check(capsys, MANDATE, trace, "--last")
    assert out.splitlines()[-1] == "LAST ENTRY 0 : NO DECISION" and code == 5
    code, out, _ = check(capsys, MANDATE, trace)
    assert code == 0, out


@needs_evaluator
def test_last_allowed_after_an_earlier_block(tmp_path, capsys):
    trace = tmp_path / "campaigns.json"
    trace.write_text(campaign("7500.00", "3000.00"), encoding="utf-8")
    code, out, _ = check(capsys, MANDATE, trace)
    assert "MONITOR 4 : ENTRY 2 BLOCK ENTRY 4 ALLOW" in out.splitlines() and code == 3
    code, out, _ = check(capsys, MANDATE, trace, "--last")
    assert out.splitlines()[-1] == "LAST ENTRY 4 : MONITOR 4 ALLOW" and code == 0


# --- Exit codes, as a program -------------------------------------------------------

@needs_evaluator
def test_exit_code_blocked():
    r = program(MANDATE, "examples/core/scenarios/mandate_campaign_budget.scn")
    assert r.returncode == 3, r.stderr
    assert r.stdout.splitlines() == expected(SCN / "mandate_campaign_budget.scn")


@needs_evaluator
def test_exit_code_not_blocked():
    r = program(MANDATE, "examples/core/scenarios/mandate_campaign_at_limit.scn", "--json")
    assert r.returncode == 0, r.stderr
    assert [triel.report_line(o) for o in json.loads(r.stdout)] \
        == expected(SCN / "mandate_campaign_at_limit.scn")


def test_exit_code_rejected_specification(tmp_path):
    scn = tmp_path / "rejected.scn"
    scn.write_text('(scenario rejected (spec "examples/semantics/execute_renaming.triel")\n'
                   '  (entry "2026-01-01T00:00:00Z" (activate) (data)))\n', encoding="utf-8")
    r = program("examples/semantics/execute_renaming.triel", scn)
    assert r.returncode == 2 and r.stdout.splitlines()[-1] == "REJECTED: EXECUTE"
    r = program("examples/semantics/execute_renaming.triel", scn, "--json")
    assert r.returncode == 2
    assert json.loads(r.stdout)[-1] == {"line": "REJECTED", "constructs": ["EXECUTE"]}
    # A specification rejected by the translator is 2, not the 4 of a rejected trace.
    r = program("examples/semantics/execute_renaming.triel", scn, "--last")
    assert r.returncode == 2 and r.stdout.splitlines()[-1] == "REJECTED: EXECUTE"


def test_exit_code_other_errors(tmp_path):
    scn = "examples/core/scenarios/mandate_campaign_budget.scn"
    r = program(MANDATE, "no/such/trace.scn")
    assert r.returncode == 1 and r.stdout == ""
    r = program("examples/core/core_payment.triel", scn)
    assert r.returncode == 1 and "is a trace of examples/core/merchant_mandate.triel" in r.stderr
    r = program(MANDATE, scn, "--evaluator", tmp_path / "no-evaluator")
    assert r.returncode == 1 and "cannot run the evaluator" in r.stderr
    bad = tmp_path / "bad.json"
    bad.write_text('{"scenario": "s", "spec": "x", "entries": [], "extra": 1}', encoding="utf-8")
    r = program(MANDATE, bad, "--json")
    assert r.returncode == 1 and r.stdout == "" and "expected a scenario" in r.stderr
    assert "Traceback" not in r.stderr


@needs_sh
def test_evaluator_without_last(tmp_path):
    """An evaluator that ignores --last (one built before it) is an error, not
    a report without a decision."""
    fake = stub(tmp_path, run_report("MONITOR 4 : ENTRY 4 BLOCK"))
    scn = "examples/core/scenarios/mandate_campaign_budget.scn"
    assert program(MANDATE, scn, "--evaluator", fake).returncode == 3
    r = program(MANDATE, scn, "--last", "--evaluator", fake)
    assert r.returncode == 1 and "printed no LAST line" in r.stderr and r.stdout == ""


@needs_evaluator
def test_evaluator_path_order(tmp_path):
    scn = "examples/core/scenarios/mandate_campaign_at_limit.scn"
    env = dict(os.environ, TRIEL_EVALUATOR=str(tmp_path / "no-evaluator"))
    r = program(MANDATE, scn, env=env)
    assert r.returncode == 1 and "no-evaluator" in r.stderr
    r = program(MANDATE, scn, "--evaluator", default_evaluator(), env=env)
    assert r.returncode == 0, r.stderr


# --- Text outside ASCII, whatever the locale ----------------------------------------------
#
# The specification and the trace are UTF-8 files with letters outside ASCII in a
# string and in a header line. triel check and triel_eval.py run in the C locale:
# with the UTF-8 mode of Python, which the C locale turns on, the evaluator must
# read its input as UTF-8; with PYTHONUTF8=0, the drivers too must read the files
# and talk to the evaluator in UTF-8. The evaluator prints a string with show, in
# decimal escapes; the header line is printed as written.

GREETING_SPEC = """\
SPECIFICATION greeting VERSION 1.0.0 JURISDICTION "Україна"
SUBJECTS { a : PARTY }
TERMS { a MUST_NOT send("Привет") WHEN s == "Привет" }
FACTORS { s : String METADATA }
INVARIANTS { i : ALWAYS(s != "Привет") }
"""

GREETING_TRACE = """\
(scenario greeting (spec "%s")
  (entry "2026-01-01T00:00:00Z" (activate) (data (s (str "Привет"))))
  (entry "2026-01-01T00:00:01Z" (act a (send (str "Привет")) must_not)
    (data (s (str "Привет")))))
"""

GREETING_REPORT = [
    "SPEC greeting",
    'METADATA JURISDICTION "Україна"',
    "ACTIVATION OK",
    "BLOCK OK",
    "TYPES OK",
    'TERM 1 MUST_NOT a send("\\1055\\1088\\1080\\1074\\1077\\1090") : BREACHED 1767225601',
    "INVARIANT i : F",
    "MONITOR 1 : ENTRY 1 BLOCK",
]


@needs_evaluator
@pytest.mark.parametrize("utf8_mode", [None, "0"], ids=["LC_ALL=C", "LC_ALL=C,PYTHONUTF8=0"])
def test_text_outside_ascii_in_the_c_locale(utf8_mode, tmp_path):
    spec = tmp_path / "greeting.triel"
    spec.write_text(GREETING_SPEC, encoding="utf-8")
    trace = tmp_path / "greeting.scn"
    trace.write_text(GREETING_TRACE % spec.resolve().as_posix(), encoding="utf-8")
    env = {k: v for k, v in os.environ.items() if k not in ("PYTHONUTF8", "PYTHONIOENCODING")}
    env["LC_ALL"] = "C"
    if utf8_mode is not None:
        env["PYTHONUTF8"] = utf8_mode
    r = program(spec, trace, env=env)
    assert (r.returncode, r.stdout.splitlines()) == (3, GREETING_REPORT), r.stderr
    r = subprocess.run([sys.executable, str(REPO / "parser" / "triel_eval.py"), str(trace)],
                       capture_output=True, text=True, encoding="utf-8", cwd=REPO, env=env)
    assert (r.returncode, r.stdout.splitlines()) == (0, GREETING_REPORT), r.stderr


# --- Exit code 4: the evaluator rejects the trace --------------------------------------

@needs_evaluator
@pytest.mark.parametrize("spec, scn, line", [
    ("examples/core/core_deadline_cure.triel", "deadline_cure_time_order", "TIME ORDER REJECTED ENTRY 2"),
    ("examples/core/core_commitment.triel", "commitment_rejected", "ACTIVATION REJECTED"),
    ("examples/core/core_numbers.triel", "numbers_ill_typed", "TYPES ILL-TYPED ENTRY 0 FACTOR order"),
])
def test_rejected_trace(spec, scn, line):
    for args in ([], ["--last"]):
        r = program(spec, SCN / f"{scn}.scn", *args)
        assert r.returncode == 4, r.stderr
        assert line in r.stdout.splitlines()


@needs_sh
def test_rejected_trace_block(tmp_path):
    """BLOCK REJECTED, which no scenario has."""
    ev = stub(tmp_path, ["ACTIVATION OK", "BLOCK REJECTED"], "LAST ENTRY 4 : NO DECISION")
    for args in ([], ["--last"]):
        r = program(MANDATE, SCN / "mandate_campaign_budget.scn", "--evaluator", ev, *args)
        assert r.returncode == 4, r.stderr
        assert "BLOCK REJECTED" in r.stdout.splitlines()


@needs_evaluator
@pytest.mark.parametrize("old, new, line", [
    ("2026-11-10T09:10:01Z", "2026-11-10T09:09:59Z", "TIME ORDER REJECTED ENTRY 2"),
    ("(price_delta_pct (dec 35.0)) (price_change_approved (bool false))))\n  (entry",
     '(price_delta_pct (str "35")) (price_change_approved (bool false))))\n  (entry',
     "TYPES ILL-TYPED ENTRY 1 FACTOR price_delta_pct"),
])
def test_rejected_trace_is_not_allowed(old, new, line, tmp_path, capsys):
    """The traces of the review: the change blocked on the trace as recorded is
    neither 0 nor 3 when the trace is rejected."""
    text = (SCN / "mandate_price_over_limit.scn").read_text(encoding="utf-8")
    assert old in text
    trace = tmp_path / "rejected.scn"
    trace.write_text(text.replace(old, new, 1), encoding="utf-8")
    for args in ([], ["--last"]):
        code, out, _ = check(capsys, MANDATE, trace, *args)
        assert line in out.splitlines() and code == 4


# --- Exit code 6: a violation, without --last ---------------------------------------------

@needs_evaluator
@pytest.mark.parametrize("scn, form", [
    ("age_verification_breach", r"^TERM .* : BREACHED \d+ "),
    ("fallback_breached", r"^TERM .* : ELSE BREACHED \d+$"),
    ("gdpr_notified_day_5", r"^TERM .* : BREACHED \d+ CURE FULFILLED$"),
    ("sequence_violation_not_last", r"^TERM \d+ COMPOSITE : .* VIOLATED NO STATUS VIOLATED ENTRY \d+$"),
    ("numbers_exact", r"^INVARIANT \S+ : F$"),
])
def test_violation(scn, form, capsys):
    """Each form of a violation alone gives 6, with no BLOCK in the report."""
    code, out, _ = check(capsys, spec_of(SCN / f"{scn}.scn"), SCN / f"{scn}.scn")
    lines = out.splitlines()
    assert any(re.search(form, line) for line in lines)
    assert not any(line.startswith("MONITOR ") and " BLOCK" in line for line in lines)
    assert code == 6


@needs_evaluator
def test_composite_violated_no_is_not_a_violation(capsys):
    scn = SCN / "sequence_two_payments.scn"
    code, out, _ = check(capsys, spec_of(scn), scn)
    assert any(" VIOLATED NO STATUS " in line for line in out.splitlines()) and code == 0


@needs_sh
def test_composite_violated_yes_with_status_done_is_not_a_violation(tmp_path, capsys):
    ev = stub(tmp_path, run_report(
        "TERM 1 COMPOSITE : DONE NO INTERRUPTED NO VIOLATED YES STATUS DONE ENTRY 1"))
    code, _, _ = check(capsys, MANDATE, SCN / "mandate_campaign_budget.scn", "--evaluator", ev)
    assert code == 0


def test_violation_rule_catches_every_breach_line():
    """Against format drift: in the 138 .expected files, the rule catches
    exactly the TERM lines with the word BREACHED, the lines with the words
    STATUS VIOLATED, and the invariants F."""
    lines = [line for scn in SCENARIOS for line in expected(scn)]
    caught = [line for line in lines if triel.violation(triel.report_json(line))]
    breached = [line for line in lines if line.startswith("TERM ") and "BREACHED" in line.split()]
    status_violated = [line for line in lines if " STATUS VIOLATED " in f" {line} "]
    invariant_false = [line for line in lines if line.startswith("INVARIANT ") and line.endswith(" : F")]
    assert len(breached) == 51 and len(status_violated) == 15 and len(invariant_false) == 15
    assert sorted(caught) == sorted(breached + status_violated + invariant_false)
    assert sum(" COMPOSITE " in line for line in caught) == len(status_violated)


# --- The order of the codes ---------------------------------------------------------------

@needs_evaluator
@pytest.mark.parametrize("scn", ["purpose_no_route", "deadline_cure_failed"])
def test_block_before_violation(scn, capsys):
    code, out, _ = check(capsys, spec_of(SCN / f"{scn}.scn"), SCN / f"{scn}.scn")
    lines = out.splitlines()
    assert any(re.search(r"^TERM .* : BREACHED ", line) for line in lines)
    assert any(line.startswith("MONITOR ") and " BLOCK" in line for line in lines) and code == 3
    if scn == "purpose_no_route":
        assert "MONITOR 2 : ENTRY 3 BLOCK" in lines


CURED = "TERM 1 MUST a b DEADLINE 10 : BREACHED 10 CURE FULFILLED"


@needs_sh
@pytest.mark.parametrize("lines, last_line, codes", [
    # A cured breach and a block: 3; the cured breach alone: 6.
    (run_report(CURED, "MONITOR 2 : ENTRY 4 BLOCK"), None, (3, 1)),
    (run_report(CURED, "MONITOR 2 : ENTRY 4 ALLOW"), None, (6, 1)),
    # A rejected trace before a block. On purpose not a report of run, which
    # prints nothing after a rejection line: it checks the order of the rules.
    (["TYPES ILL-TYPED ENTRY 1 FACTOR f", "MONITOR 2 : ENTRY 4 BLOCK"], None, (4, 1)),
    # With --last only the LAST line counts, after a rejection.
    (run_report(CURED, "MONITOR 2 : ENTRY 4 BLOCK"), "LAST ENTRY 4 : MONITOR 2 BLOCK", (3, 3)),
    (run_report(CURED, "MONITOR 2 : ENTRY 2 BLOCK ENTRY 4 ALLOW"), "LAST ENTRY 4 : MONITOR 2 ALLOW",
     (3, 0)),
    (run_report(CURED, "INVARIANT i : F"), "LAST ENTRY 4 : NO DECISION", (6, 5)),
    (["ACTIVATION REJECTED"], "LAST ENTRY 4 : NO DECISION", (4, 4)),
    (run_report("MONITOR 2 : ENTRY 4 ALLOW", "MONITOR 3 : ENTRY 4 BLOCK"),
     "LAST ENTRY 4 : MONITOR 2 ALLOW MONITOR 3 BLOCK", (3, 3)),
])
def test_order_of_the_codes(lines, last_line, codes, tmp_path, capsys):
    ev = stub(tmp_path, lines, last_line)
    scn = SCN / "mandate_campaign_budget.scn"
    assert check(capsys, MANDATE, scn, "--evaluator", ev)[0] == codes[0]
    assert check(capsys, MANDATE, scn, "--evaluator", ev, "--last")[0] == codes[1]


@needs_sh
@pytest.mark.parametrize("lines, last_line, args, message", [
    (run_report("MONITOR 4 : ENTRY 4 BLOCK"), "LAST ENTRY 4 : MONITOR 4 MAYBE", ["--last"],
     "cannot read the report"),
    (run_report("MONITOR 4 : ENTRY 4 BLOCK"), "LAST ENTRY 4 :", ["--last"], "cannot read the report"),
    (run_report("MONITOR 4 : ENTRY 4 BLOCK", "LAST ENTRY 4 : MONITOR 4 BLOCK"), None, [],
     "a LAST line without --last"),
    (run_report("MONITOR 4 : ENTRY 4 MAYBE"), None, [], "cannot read the report"),
    (run_report("SOMETHING ELSE"), None, [], "unknown line"),
    # No report: the evaluator prints nothing and exits 0, as /bin/true does.
    ([], None, [], "no report of the evaluator"),
    ([], None, ["--last"], "printed no LAST line"),
    # Only a LAST line (printed with --last), no line of run behind it.
    ([], "LAST ENTRY 2 : MONITOR 1 ALLOW", [], "no report of the evaluator"),
    ([], "LAST ENTRY 2 : MONITOR 1 ALLOW", ["--last"], "no report of the evaluator"),
])
def test_report_not_recognised(lines, last_line, args, message, tmp_path, capsys):
    """A report that is missing, a LAST line that is not one of its forms, or a
    line that is not a line of the report, is an error, 1, with nothing on
    standard output."""
    ev = stub(tmp_path, lines, last_line)
    code, out, err = check(capsys, MANDATE, SCN / "mandate_price_over_limit.scn", "--evaluator", ev, *args)
    assert code == 1 and out == "" and message in err


# --- The JSON trace is checked like a .scn file --------------------------------------

ACTIVATE = '{"time": "2026-11-10T09:00:00Z", "event": {"kind": "activate"}, "data": %s}'


@pytest.mark.parametrize("data, message", [
    ('{"a": {"int": 1}, "a": {"int": 2}}', "a is given twice"),
    ('{"a": {"bool": "true"}}', "not a value"),
    ('{"a": {"int": 1.0}}', "not a value"),
    ('{"a": {"int": true}}', "not a value"),
    ('{"a": {"dec": 1.5}}', "not a value"),
    ('{"a": {"dec": "1"}}', "not a value"),
    ('{"a": {"time": "2026-11-10 09:00:00"}}', "not an ISO-8601 UTC time"),
    ('{"a": {"int": 1, "dec": "1.0"}}', "not a value"),
    ('{"a b": {"int": 1}}', "not a name"),
    ('{"a": {"int": NaN}}', "not JSON"),
    ('[]', "expected the data as an object"),
])
def test_json_trace_errors(data, message, tmp_path, capsys):
    trace = tmp_path / "t.json"
    trace.write_text('{"scenario": "s", "spec": "%s", "entries": [%s]}' % (MANDATE, ACTIVATE % data),
                     encoding="utf-8")
    code, out, err = check(capsys, MANDATE, trace)
    assert code == 1 and out == "" and message in err


@pytest.mark.parametrize("text, message", [
    ('{"scenario": "s", "spec": "%s", "entries": []}' % MANDATE, "needs the activation entry"),
    ('{"scenario": "s", "spec": "%s", "entries": [%s], "x": 1}' % (MANDATE, ACTIVATE % "{}"),
     "expected a scenario"),
    ('{"scenario": "s", "spec": "%s", "entries": [{"time": "2026-11-10T09:00:00Z", '
     '"event": {"kind": "tick"}, "data": {}}]}' % MANDATE, "the first entry must be (activate)"),
    ('{"scenario": "s", "spec": "%s", "entries": [%s, {"time": "2026-11-10T09:00:00Z", '
     '"event": {"kind": "act", "subject": "agent", "action": "x", "polarity": "should"}, '
     '"data": {}}]}' % (MANDATE, ACTIVATE % "{}"), "not an event"),
    ('{"scenario": "s", "spec": "%s", "entries": [%s, {"time": "2026-11-10T09:00:00Z", '
     '"event": {"kind": "act", "subject": "agent", "action": {"name": "x", "args": '
     '[{"record": {}}]}, "polarity": "must"}, "data": {}}]}' % (MANDATE, ACTIVATE % "{}"),
     "not an argument"),
    ('{"scenario": "s", "spec": "%s", "entries": [%s, {"time": "2026-11-10T09:00:00Z", '
     '"event": {"kind": "activate"}, "data": {}}]}' % (MANDATE, ACTIVATE % "{}"),
     "only in the first entry"),
    ('{"scenario": "s", "spec": "x', "not JSON"),
])
def test_json_trace_structure_errors(text, message, tmp_path, capsys):
    trace = tmp_path / "t.json"
    trace.write_text(text, encoding="utf-8")
    code, out, err = check(capsys, MANDATE, trace)
    assert code == 1 and out == "" and message in err


# --- Report lines and their JSON --------------------------------------------------------

@pytest.mark.parametrize("line", [
    "SPEC t",
    "METADATA JURISDICTION \"EU\"",
    "METADATA DID holder \"did:example:holder 17\"",
    "METADATA PROVES residence self IN SET {\"EU\", \"EEA\"}",
    "METADATA BOUND_TO income holder session_nonce",
    "METADATA SOURCE amount alice",
    "METADATA POLARITY delay_days -1.0",
    "REJECTED: AND (term); EXECUTE",
    "TIME ORDER REJECTED ENTRY 2",
    "ACTIVATION REJECTED",
    "BLOCK REJECTED",
    "TYPES ILL-TYPED ENTRY 1 FACTOR amount",
    "TERM 1 MUST a b DEADLINE NONE : PENDING",
    "TERM 1 MUST a b DEADLINE 10 : BREACHED 10 CLOSED",
    "TERM 1 MUST a b DEADLINE 10 : BREACHED 10 TERMINATED",
    "TERM 1 MUST a b DEADLINE 10 : BREACHED 10 NOTIFY c PENALTY 1/3 PENALTY 5 CAPPED ESCALATED d PENDING",
    "TERM 1 MUST a b DEADLINE 10 : BREACHED 10 PENALTY UNDEFINED PENALTY NEGATIVE -2.5 CURE BREACHED 20",
    'TERM 1 MUST a pay(c, "x : y", "(", "say \\"hi\\"", -1.5) DEADLINE -5 : FULFILLED',
    "TERM 1 MUST a b DEADLINE 10 ELSE c d DEADLINE NONE : ELSE PENDING",
    "TERM 2 MUST_NOT a b : PENDING",
    "TERM 2 MAY a b(x.y) : FULFILLED",
    "TERM 3 ON_BREACH a : UNBOUND",
    "TERM 4 COMPOSITE : DONE UNKNOWN INTERRUPTED NO VIOLATED YES STATUS UNKNOWN",
    "INVARIANT i : F",
    "MONITOR 2 : ENTRY 1 BLOCK",
    "LAST ENTRY 0 : NO DECISION",
    "LAST ENTRY 3 : MONITOR 1 ALLOW MONITOR 2 BLOCK",
])
def test_report_line_round_trip(line):
    o = triel.report_json(line)
    assert triel.report_line(o) == line
    assert triel.report_line(json.loads(json.dumps(o))) == line


@pytest.mark.parametrize("line", [
    "",
    "SPEC",
    "FOO bar",
    "ACTIVATION  OK",
    "ACTIVATION OK ",
    "ACTIVATION MAYBE",
    "TERM 1 MUST a b",
    "TERM 1 MAY a b : PENDING extra",
    "TERM x MAY a b : PENDING",
    "TERM 1 MUST a b DEADLINE 10 : BREACHED 10 NOTIFY c",
    'TERM 1 MUST a pay("x) DEADLINE 1 : PENDING',
    "MONITOR 1 :",
    "LAST ENTRY 1 : MONITOR 1 MAYBE",
])
def test_report_line_refused(line):
    with pytest.raises(triel.BadLine):
        triel.report_json(line)


def test_json_lines_describe_the_report_line_kinds():
    """Every kind of line of examples/core/README.md, Output, is named in the
    JSON section of evaluator/README.md with its fields."""
    doc = (REPO / "evaluator/README.md").read_text(encoding="utf-8")
    for kind in ["SPEC", "METADATA", "REJECTED", "TIME ORDER REJECTED", "ACTIVATION", "BLOCK",
                 "TYPES", "TERM", "INVARIANT", "MONITOR", "LAST"]:
        assert f'`"line": "{kind}"`' in doc, kind


def readme_blocks(lang: str):
    """The fenced blocks of evaluator/README.md whose info string is lang."""
    out, info = [], None
    for line in (REPO / "evaluator/README.md").read_text(encoding="utf-8").splitlines(keepends=True):
        if info is None and line.startswith("```"):
            info, body = line[3:].strip(), []
        elif info is not None and line.strip() == "```":
            if info == lang:
                out.append("".join(body))
            info = None
        elif info is not None:
            body.append(line)
    return out


@needs_evaluator
def test_readme_example(capsys):
    """The example of evaluator/README.md is the output of the command."""
    scn = SCN / "mandate_price_over_limit.scn"
    code, out, _ = check(capsys, MANDATE, scn, "--last")
    shown = [b for b in readme_blocks("") if b.startswith("SPEC merchant_mandate")]
    assert shown == [out] and code == 3


@needs_evaluator
def test_readme_json_trace(tmp_path, capsys):
    """The JSON trace of evaluator/README.md is mandate_price_over_limit.scn."""
    scn = SCN / "mandate_price_over_limit.scn"
    [text] = [b for b in readme_blocks("json") if b.startswith('{"scenario"')]
    assert sexp(scenario_input(triel.read_trace(text))) \
        == sexp(scenario_input(read_sexp(scn.read_text(encoding="utf-8"))))
    trace = tmp_path / "t.json"
    trace.write_text(text, encoding="utf-8")
    code, out, _ = check(capsys, MANDATE, trace)
    assert out.splitlines() == expected(scn) and code == 3


# --- The installed package and triel actions ------------------------------------

FIND = ("import sys; sys.path.insert(0, sys.argv[1]); import triel_eval; "
        "from triel_to_core import Str; print(triel_eval.installed(), triel_eval.find_spec(Str(sys.argv[2])))")


def test_installed_reads_a_relative_spec_against_the_current_directory(tmp_path):
    """In a copy of parser/ with PROVENANCE.json beside it (the layout of the installed
    package triel_lang), a relative spec path is read against the current directory;
    without the file, against the root of the repository above parser/."""
    root = tmp_path / "root"
    (root / "parser").mkdir(parents=True)
    for f in ("triel_eval.py", "triel_to_core.py", "triel.py", "triel_host.py", "triel.lark", "hidden_characters.txt"):
        (root / "parser" / f).write_bytes((REPO / "parser" / f).read_bytes())
    cwd = tmp_path / "cwd"
    for d in (root, cwd):
        (d / "sub").mkdir(parents=True)
        (d / "sub" / "a.triel").write_text(f"-- {d.name}\n", encoding="utf-8")

    def find():
        r = subprocess.run([sys.executable, "-I", "-c", FIND, str(root / "parser"), "sub/a.triel"],
                           capture_output=True, text=True, encoding="utf-8", cwd=cwd)
        assert r.returncode == 0, r.stderr
        return r.stdout.split()

    assert find() == ["False", str(root / "sub" / "a.triel")]
    (root / "PROVENANCE.json").write_text("{}", encoding="utf-8")
    assert find() == ["True", str(cwd / "sub" / "a.triel")]
    (cwd / "sub" / "a.triel").unlink()
    r = subprocess.run([sys.executable, "-I", "-c", FIND, str(root / "parser"), "sub/a.triel"],
                       capture_output=True, text=True, encoding="utf-8", cwd=cwd)
    assert r.returncode != 0 and "specification not found: sub/a.triel" in r.stderr


@pytest.mark.parametrize("spec", sorted(str(p.relative_to(REPO)) for p in (REPO / "examples/core").glob("*.triel"))
                         + ["examples/core/no_such_file.triel"])
def test_actions_is_the_actions_of_the_translator(spec):
    """triel actions SPEC gives byte for byte the standard output, the standard error and
    the exit code of triel_to_core.py --actions SPEC."""
    a = subprocess.run([sys.executable, TRIEL, "actions", spec], capture_output=True, cwd=REPO)
    b = subprocess.run([sys.executable, str(REPO / "parser" / "triel_to_core.py"), "--actions", spec],
                       capture_output=True, cwd=REPO)
    assert (a.returncode, a.stdout, a.stderr) == (b.returncode, b.stdout, b.stderr)
    assert a.returncode == (1 if "no_such_file" in spec else a.returncode)


# A specification with a hidden character (formal/core/CORE.md, section 10.6) is
# rejected before it is parsed: the line REJECTED alone, and exit code 2.
@pytest.mark.parametrize("note, cp", [(chr(0x202E), 0x202E), ("x\ry", 0x000D)],
                         ids=["U+202E in a comment", "a CR alone"])
def test_a_specification_with_a_hidden_character_is_rejected(note, cp, tmp_path):
    spec = tmp_path / "hidden.triel"
    spec.write_bytes(("SPECIFICATION hidden VERSION 1.0.0\n"
                      f"-- a note{note}\n"
                      "SUBJECTS { a : PARTY, b : PARTY }\nTERMS { a MUST pay }\n"
                      "FACTORS { f : Boolean METADATA }\nINVARIANTS { i : ALWAYS(f) }\n").encode("utf-8"))
    scn = tmp_path / "hidden.scn"
    scn.write_text(f'(scenario hidden (spec "{spec.as_posix()}")\n'
                   '  (entry "2026-01-01T00:00:00Z" (activate) (data (f (bool true)))))\n', encoding="utf-8")
    reason = f"hidden character U+{cp:04X}"
    r = program(spec, scn)
    assert (r.returncode, r.stdout.splitlines()) == (2, [f"REJECTED: {reason}"]), r.stderr
    r = program(spec, scn, "--json")
    assert r.returncode == 2
    assert json.loads(r.stdout) == [{"line": "REJECTED", "constructs": [reason]}]
    r = program(spec, scn, "--last")
    assert (r.returncode, r.stdout.splitlines()) == (2, [f"REJECTED: {reason}"])


def test_a_hidden_character_by_escape_is_rejected_after_the_header(tmp_path):
    spec = tmp_path / "hidden_escape.triel"
    spec.write_text("SPECIFICATION hidden_escape VERSION 1.0.0\n"
                    "SUBJECTS { a : PARTY, b : PARTY }\nTERMS { a MUST pay(\"x\\u200By\") }\n"
                    "FACTORS { f : Boolean METADATA }\nINVARIANTS { i : ALWAYS(f) }\n", encoding="utf-8")
    scn = tmp_path / "hidden_escape.scn"
    scn.write_text(f'(scenario hidden_escape (spec "{spec.as_posix()}")\n'
                   '  (entry "2026-01-01T00:00:00Z" (activate) (data (f (bool true)))))\n', encoding="utf-8")
    r = program(spec, scn)
    assert (r.returncode, r.stdout.splitlines()[-1]) == (2, "REJECTED: hidden character U+200B"), r.stderr
    r = program(spec, scn, "--json")
    assert r.returncode == 2
    assert json.loads(r.stdout)[-1] == {"line": "REJECTED", "constructs": ["hidden character U+200B"]}


@needs_evaluator
def test_a_specification_with_one_byte_order_mark_and_cr_lf_is_read(tmp_path):
    text = ("SPECIFICATION hidden_bom VERSION 1.0.0\n"
            "SUBJECTS { a : PARTY, b : PARTY }\nTERMS { a MUST pay }\n"
            "FACTORS { f : Boolean METADATA }\nINVARIANTS { i : ALWAYS(f) }\n")
    plain, marked = tmp_path / "plain.triel", tmp_path / "marked.triel"
    plain.write_text(text, encoding="utf-8")
    marked.write_bytes((chr(0xFEFF) + text.replace("\n", "\r\n")).encode("utf-8"))
    runs = []
    for spec in (plain, marked):
        scn = tmp_path / f"{spec.stem}.scn"
        scn.write_text(f'(scenario hidden_bom (spec "{spec.as_posix()}")\n'
                       '  (entry "2026-01-01T00:00:00Z" (activate) (data (f (bool true)))))\n', encoding="utf-8")
        runs.append(program(spec, scn))
    assert runs[0].returncode == runs[1].returncode == 0, runs[1].stdout + runs[1].stderr
    assert runs[0].stdout == runs[1].stdout


# --- --core FILE: the translation kept ------------------------------------------------------
#
# FILE keeps the translation of a specification under a key of its bytes and of the
# programs that translate it (parser/triel.py, the module docstring). These tests check
# the report with and without it, which FILE is used, and which is not.

def not_translated(source):
    raise AssertionError("the specification was translated, though FILE keeps its translation")


def scenarios_by_spec():
    by = {}
    for scn in SCENARIOS:
        by.setdefault(spec_of(scn), []).append(scn)
    return by


def rejected_scenarios(tmp_path):
    """Two specifications that the translator rejects, each with a trace: one after its
    header (EXECUTE), one before it is parsed (a hidden character, no header)."""
    hidden = tmp_path / "hidden.triel"
    hidden.write_text("SPECIFICATION hidden VERSION 1.0.0\n-- a note" + chr(0x202E) + "\n"
                      "SUBJECTS { a : PARTY }\nTERMS { a MUST pay }\n"
                      "FACTORS { f : Boolean METADATA }\nINVARIANTS { i : ALWAYS(f) }\n",
                      encoding="utf-8")
    out = []
    for spec in ("examples/semantics/execute_renaming.triel", hidden.as_posix()):
        scn = tmp_path / (Path(spec).stem + ".scn")
        scn.write_text(f'(scenario r (spec "{spec}")\n'
                       '  (entry "2026-01-01T00:00:00Z" (activate) (data (f (bool true)))))\n',
                       encoding="utf-8")
        out.append((spec, scn))
    return out


@needs_evaluator
def test_check_core_same_report(tmp_path, capsys, monkeypatch):
    """For every specification of examples/core that a scenario names, and for every one
    of its scenarios, the exit code, standard output and standard error of triel check,
    as text and with --last --json, are those without --core FILE: when FILE is written,
    and again when the kept FILE is used, the translator then not being run (it raises).
    So are those of two specifications that the translator rejects, one before it is
    parsed. A FILE is kept for each specification.

    Wrong implementation on which it fails (run on it): a FILE that keeps the core term
    and the line SPEC but not the lines METADATA, so that a kept translation prints its
    report without them (the first scenario of the first specification with a
    METADATA line differs at its second run)."""
    pairs = [(spec, scn) for spec, scns in scenarios_by_spec().items() for scn in scns]
    pairs += rejected_scenarios(tmp_path)
    kept = set()
    for spec, scn in pairs:
        core = tmp_path / ("core_" + Path(spec).stem + ".json")
        for more in ([], ["--last", "--json"]):
            want = check(capsys, spec, scn, *more)
            assert check(capsys, spec, scn, *more, "--core", core) == want, (scn, more)
            monkeypatch.setattr(triel, "translate", not_translated)
            assert check(capsys, spec, scn, *more, "--core", core) == want, (scn, more)
            monkeypatch.setattr(triel, "translate", _translate)
        assert core.is_file(), spec
        kept.add(core.name)
    assert len(kept) == len({spec for spec, _ in pairs})


def copy_of_parser(tmp_path):
    """A root with a copy of the four programs of triel check and of the table of
    hidden characters that the translator reads in parser/, the specification
    MANDATE and the scenario mandate_price_over_limit.scn."""
    root = tmp_path / "root"
    (root / "parser").mkdir(parents=True)
    for f in ("triel.py", "triel_eval.py", "triel_to_core.py", "triel.lark", "hidden_characters.txt"):
        shutil.copyfile(REPO / "parser" / f, root / "parser" / f)
    (root / "examples/core/scenarios").mkdir(parents=True)
    shutil.copyfile(REPO / MANDATE, root / MANDATE)
    for scn in ("mandate_price_over_limit", "payment_capped"):
        shutil.copyfile(SCN / f"{scn}.scn", root / "examples/core/scenarios" / f"{scn}.scn")
    shutil.copyfile(REPO / "examples/core/core_payment.triel", root / "examples/core/core_payment.triel")
    return root


def program_in(root, spec, scn, *more):
    """triel check of the copy under root, as a program: (exit code, stdout, stderr)."""
    r = subprocess.run([sys.executable, "-I", str(root / "parser" / "triel.py"), "check", spec,
                        scn, "--evaluator", default_evaluator(), *map(str, more)],
                       capture_output=True, text=True, encoding="utf-8", cwd=root)
    return r.returncode, r.stdout, r.stderr


def key_of(core: Path) -> str:
    return json.loads(core.read_text(encoding="utf-8"))["key"]


@needs_evaluator
def test_check_core_not_used_when_the_key_differs(tmp_path):
    """A kept FILE is not used, and FILE is written again under the new key, when the key
    differs: other bytes of the specification at the same path, with the same length and
    the same time of the file; another specification; and a change of each of the four
    programs (triel_to_core.py, triel.lark, triel.py, triel_eval.py) and of the table
    of hidden characters (hidden_characters.txt, a comment line after its last line)
    in a copy of parser/. The change of triel_to_core.py changes the report (a marker
    in the line SPEC), the others only the key (a comment).

    Wrong implementation on which it fails (run on it): a key without the bytes of
    triel.lark (the copy with a comment added to triel.lark uses the kept FILE, which is
    not written again). Also: a key of the length of the specification and not of its
    bytes (the specification with another name of the same length keeps the old SPEC
    line)."""
    root = copy_of_parser(tmp_path)
    spec, scn = MANDATE, "examples/core/scenarios/mandate_price_over_limit.scn"
    core = tmp_path / "core.json"
    # Other bytes of the same length at the same path, the time of the file put back.
    want = program_in(root, spec, scn, "--last", "--json")
    assert program_in(root, spec, scn, "--last", "--json", "--core", core) == want
    before = key_of(core)
    path = root / spec
    text, st = path.read_text(encoding="utf-8"), path.stat()
    path.write_text(text.replace("SPECIFICATION merchant_mandate", "SPECIFICATION merchant_mandatX", 1),
                    encoding="utf-8")
    os.utime(path, ns=(st.st_atime_ns, st.st_mtime_ns))
    assert path.stat().st_size == st.st_size
    want = program_in(root, spec, scn, "--last", "--json")
    assert '"merchant_mandatX"' in want[1]
    assert program_in(root, spec, scn, "--last", "--json", "--core", core) == want
    assert key_of(core) != before
    path.write_text(text, encoding="utf-8")
    # Another specification, with the FILE of the first.
    other = ("examples/core/core_payment.triel", "examples/core/scenarios/payment_capped.scn")
    before = key_of(core)
    want = program_in(root, *other)
    assert program_in(root, *other, "--core", core) == want and "SPEC core_payment" in want[1]
    assert key_of(core) != before
    # Each of the four programs changed, and the table of hidden characters.
    line = 'return [] if tr.name is None else [f"SPEC {tr.name}"] + tr.metadata'
    for name, old, new in (("triel_to_core.py", line, line.replace('f"SPEC {tr.name}"',
                                                                  'f"SPEC {tr.name} CHANGED"')),
                           ("triel.lark", None, "\n// a comment of the test\n"),
                           ("triel.py", None, "\n# a comment of the test\n"),
                           ("triel_eval.py", None, "\n# a comment of the test\n"),
                           ("hidden_characters.txt", None, "# a comment of the test\n")):
        program_in(root, spec, scn, "--core", core)
        before = key_of(core)
        f = root / "parser" / name
        source = f.read_text(encoding="utf-8")
        assert old is None or source.count(old) == 1
        f.write_text(source.replace(old, new) if old else source + new, encoding="utf-8")
        want = program_in(root, spec, scn)
        assert program_in(root, spec, scn, "--core", core) == want, name
        assert key_of(core) != before, name
        if old is not None:
            assert "SPEC merchant_mandate CHANGED" in want[1]
        f.write_text(source, encoding="utf-8")


@needs_evaluator
def test_check_core_key_has_the_versions(tmp_path, capsys, monkeypatch):
    """The key of a kept FILE has the version of lark and the version of Python. FILE
    is written under the versions of this process; then with another version of lark
    (lark.__version__), and again with another version of Python (sys.version), each
    alone, the kept FILE is not used: the translator runs again, FILE is written under
    a new key, and the exit code, standard output and standard error are those of the
    first run, as text and with --last --json; a second run with that version uses
    the FILE it wrote (the translator does not run). Back at the versions of this
    process, FILE is written again under its first key.

    Wrong implementation on which it fails (run on it): a key without the version of
    lark (with another version of lark the kept FILE is used and the translator does
    not run). Also (run on it): a key without the version of Python."""
    scn = SCN / "mandate_price_over_limit.scn"
    core = tmp_path / "core.json"
    runs = []

    def counted(text):
        runs.append(text)
        return _translate(text)

    monkeypatch.setattr(triel, "translate", counted)
    for more in ([], ["--last", "--json"]):
        want = check(capsys, MANDATE, scn, *more)
        assert want[0] == 3
        first = None
        for module, name, other in ((triel.lark, "__version__", "0.0.0+test"),
                                    (triel.sys, "version", "0.0.0 (test)")):
            assert check(capsys, MANDATE, scn, *more, "--core", core) == want, name
            if first is None:
                first = key_of(core)
            assert key_of(core) == first, name
            n = len(runs)
            assert check(capsys, MANDATE, scn, *more, "--core", core) == want, name
            assert len(runs) == n, name  # the kept FILE is used
            with monkeypatch.context() as m:
                m.setattr(module, name, other)
                assert check(capsys, MANDATE, scn, *more, "--core", core) == want, name
                assert len(runs) == n + 1, name  # not used: the translator ran again
                assert key_of(core) != first, name
                assert check(capsys, MANDATE, scn, *more, "--core", core) == want, name
                assert len(runs) == n + 1, name  # the FILE written under the new key is used
        assert check(capsys, MANDATE, scn, *more, "--core", core) == want
        assert key_of(core) == first


@needs_evaluator
def test_check_core_used(tmp_path, capsys, monkeypatch):
    """A kept FILE is read: edited under its key, it changes the report. A marker in its
    line SPEC is printed; the core term of another specification is evaluated in place of
    the translation (the trace then names factors that core does not declare); a reason in
    rejected, with core null, makes the report REJECTED with exit code 2. The translator
    is never run once FILE is written.

    Wrong implementation on which it fails (run on it): --core that translates the
    specification at every call and only writes FILE (the translator raises at the second
    call)."""
    scn = SCN / "mandate_price_over_limit.scn"
    core = tmp_path / "core.json"
    want = check(capsys, MANDATE, scn, "--core", core)
    assert want[0] == 3
    other = triel.translation((REPO / "examples/core/core_payment.triel").read_bytes())[2]
    monkeypatch.setattr(triel, "translate", not_translated)
    x = json.loads(core.read_text(encoding="utf-8"))

    def with_file(**changes):
        core.write_text(json.dumps(dict(x, **changes), ensure_ascii=False), encoding="utf-8")
        return check(capsys, MANDATE, scn, "--core", core)

    assert with_file() == want
    code, out, _ = with_file(header=["SPEC merchant_mandate_MARK"] + x["header"][1:])
    assert out.splitlines()[0] == "SPEC merchant_mandate_MARK" and code == 3
    assert out.splitlines()[1:] == want[1].splitlines()[1:]
    code, out, _ = with_file(core=other)
    assert (code, out) != want[:2]
    assert with_file(rejected=["MARK"], core=None)[:2] == (2, "\n".join(
        x["header"] + ["REJECTED: MARK"]) + "\n")


@needs_evaluator
def test_check_core_unreadable_file(tmp_path, capsys):
    """A FILE that cannot be read as a kept translation is not used and nothing fails: the
    exit code, standard output and standard error are those without --core, for an empty
    file, the file cut in half, bytes that are not UTF-8, text that is not JSON, NaN, an
    array, an object without a key, with one more key, with a key of another type, with a
    lone surrogate (\\ud800) in a line, with core null while rejected is empty, and a
    folder. FILE is then written again whole, but for the folder, which stays a folder,
    with no temporary file beside it. A FILE in a folder that does not exist is not
    written, and is not an error either.

    Wrong implementation on which it fails (run on it): kept() that reads FILE with
    json.loads outside its try, so that a file that is not JSON ends triel check with a
    traceback and exit code 1."""
    scn = SCN / "mandate_price_over_limit.scn"
    seed = tmp_path / "seed.json"
    check(capsys, MANDATE, scn, "--core", seed)
    good = seed.read_bytes()
    x = json.loads(good)
    bad = {"empty": b"", "half": good[: len(good) // 2], "latin1": "é".encode("latin-1"),
           "not_json": b"core", "nan": b"NaN", "array": b"[]",
           "no_key": json.dumps({k: v for k, v in x.items() if k != "core"}).encode(),
           "more": json.dumps(dict(x, more=1)).encode(),
           "header_text": json.dumps(dict(x, header="SPEC x")).encode(),
           "surrogate": json.dumps(dict(x, header=["SPEC \ud800"])).encode(),
           "core_null": json.dumps(dict(x, core=None)).encode()}
    for more in ([], ["--last", "--json"]):
        want = check(capsys, MANDATE, scn, *more)
        for name, data in bad.items():
            f = tmp_path / f"{name}.json"
            f.write_bytes(data)
            assert check(capsys, MANDATE, scn, *more, "--core", f) == want, name
            assert f.read_bytes() == good, name
        folder = tmp_path / "folder"
        folder.mkdir(exist_ok=True)
        assert check(capsys, MANDATE, scn, *more, "--core", folder) == want
        assert folder.is_dir() and list(folder.iterdir()) == []
        missing = tmp_path / "no_such_folder" / "core.json"
        assert check(capsys, MANDATE, scn, *more, "--core", missing) == want
        assert not missing.parent.exists()
    assert sorted(p.name for p in tmp_path.iterdir() if p.name.startswith(".")) == []


# --- The checks of the trace around the evaluator ----------------------------------------
#
# Each rule of evaluator/README.md, "Exit codes" (refusals and warnings), with a wrong
# trace, the right trace beside it, and a trace close to the border that the rule must
# leave alone. The specification and the traces are written here.

FAULTS = """SPECIFICATION faults VERSION 1.0.0

SUBJECTS {
  agent : SYSTEM,
  carrier : PARTY
}

TERMS {
  agent MUST_NOT transfer WHEN cap < week_sum;
  agent MUST_NOT refund WHEN cap < week_sum;
  agent MUST_NOT ship WHEN weight > max_weight;
  agent MUST_NOT sell WHEN rate < floor;
  agent MUST_NOT open WHEN DEFAULT(locked, false) == true;
  agent MUST_NOT close WHEN alert == true;
  agent MUST_NOT lift(3) WHEN weight > max_weight;
  carrier MUST deliver WITHIN 1 DAY
}

FACTORS {
  value : Decimal METADATA,
  cap : Decimal METADATA,
  weight : Decimal METADATA,
  max_weight : Decimal METADATA,
  note : String METADATA,
  rate : Decimal METADATA MAX_AGE 30 SECONDS ON_STALE BLOCK,
  floor : Decimal METADATA,
  locked : Boolean METADATA,
  sensor : Boolean METADATA
}

DERIVED {
  week_sum := TOTAL value ON agent transfer WITHIN 7 DAYS,
  alert := RECENT ON ARRIVAL sensor WITHIN 30 SECONDS
}

INVARIANTS {
  i : SAFETY : ALWAYS(true)
}
"""

# The data of every entry, unless an entry changes it; None leaves a name out.
DATA = {"value": "(dec 1.0)", "cap": "(dec 1.5)", "weight": "(dec 5.0)", "max_weight": "(dec 20.0)",
        "note": '(str "a")', "floor": "(dec 1.0)"}


def act(action, subject="agent"):
    return f"(act {subject} {action} must_not)"


def faults_spec(tmp_path) -> Path:
    p = tmp_path / "faults.triel"
    p.write_text(FAULTS, encoding="utf-8")
    return p


def fault_trace(tmp_path, name, entries) -> Path:
    """A trace of FAULTS: the activation at 10:00:00 with DATA, unless the first entry is
    one, then entries (TIME, EVENT, CHANGES), TIME HH:MM:SS of 2 November 2026 and CHANGES
    a dict over DATA."""
    def data(changes):
        d = {k: v for k, v in dict(DATA, **changes).items() if v is not None}
        return " ".join(f"({k} {v})" for k, v in d.items())
    rows = list(entries) if entries[0][1] == "(activate)" else [("10:00:00", "(activate)", {})] + list(entries)
    p = tmp_path / f"{name}.scn"
    p.write_text(f'(scenario {name} (spec "{faults_spec(tmp_path).as_posix()}")\n' + "\n".join(
        f'  (entry "2026-11-02T{t}Z" {e} (data {data(c)}))' for t, e, c in rows) + ")\n", encoding="utf-8")
    return p


def answers(tmp_path, capsys, monkeypatch, name, entries, last=True):
    """triel check on the trace, with --last or without it: the exit code, standard output
    and the lines of standard error without the name of the trace before them. With --json
    the code and standard error are the same; a refused trace has nothing on standard
    output, and a trace that is not refused has the exit code and the standard output of
    triel check without the checks of the trace."""
    spec, scn = faults_spec(tmp_path), fault_trace(tmp_path, name, entries)
    more = ["--last"] if last else []
    got = {}
    for form in ([], ["--json"]):
        code, out, err = check(capsys, spec, scn, *more, *form)
        lines = err.splitlines()
        assert all(x.startswith(f"{scn}: ") for x in lines), lines
        with monkeypatch.context() as m:
            m.setattr(triel, "trace_faults", lambda *args: ([], []))
            without = check(capsys, spec, scn, *more, *form)
        assert (code, out) == ((1, "") if code == 1 else without[:2]), (name, form)
        got[tuple(form)] = (code, out, [x[len(f"{scn}: "):] for x in lines])
    assert got[()][::2] == got[("--json",)][::2], name
    return got[()]


TOTAL_TWICE = ("entry 3: the entry before the action is itself an event of week_sum; TOTAL does not add the "
               "amount of the action")


@needs_evaluator
def test_r2_the_entry_before_the_action_is_an_event_of_its_total(tmp_path, capsys, monkeypatch):
    """R2: two transfers one after the other, under a total of the transfers with a cap of
    1.5 and 1.0 each: the second is refused, where the evaluator alone allows it (the
    total of the entry before it does not add its amount). With a tick before each the
    second is blocked, and nothing is said. Two refunds one after the other, which the
    same total limits but which are not its events, are left alone."""
    wrong = [("10:00:01", "(tick)", {}), ("10:00:01", act("transfer"), {}), ("10:00:01", act("transfer"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "r2_wrong", wrong)[::2] == (1, [TOTAL_TWICE])
    assert answers(tmp_path, capsys, monkeypatch, "r2_wrong", wrong, last=False)[::2] == (1, [TOTAL_TWICE])
    right = [("10:00:01", e, {}) for _ in range(2) for e in ("(tick)", act("transfer"))]
    assert answers(tmp_path, capsys, monkeypatch, "r2_right", right)[::2] == (3, [])
    border = [("10:00:01", "(tick)", {}), ("10:00:01", act("refund"), {}), ("10:00:01", act("refund"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "r2_border", border)[::2] == (0, [])


def differ(j, name):
    return f"entry {j}: the entry before the action and the action differ in {name}"


@needs_evaluator
def test_r4_the_entry_before_the_action_and_the_action_differ(tmp_path, capsys, monkeypatch):
    """R4: a tick with the weight 5.0 and a shipment of 30.0 over a maximum of 20.0, refused,
    where the evaluator alone allows it; with 30.0 in both, blocked and nothing said. A
    weight in one entry and not in the other differs too, and so does the summand of a
    total that the condition reads (value, for transfer). A difference in a name that the
    condition does not read (note) and 5.0 beside 5.00 are left alone."""
    wrong = [("10:00:01", "(tick)", {}), ("10:00:01", act("ship"), {"weight": "(dec 30.0)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r4_wrong", wrong)[::2] == (1, [differ(2, "weight")])
    right = [("10:00:01", "(tick)", {"weight": "(dec 30.0)"}), ("10:00:01", act("ship"), {"weight": "(dec 30.0)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r4_right", right)[::2] == (3, [])
    absent = [("10:00:01", "(tick)", {"weight": None}), ("10:00:01", act("ship"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "r4_absent", absent)[::2] == (1, [differ(2, "weight")])
    summand = [("10:00:01", "(tick)", {"value": "(dec 0.5)"}), ("10:00:01", act("transfer"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "r4_summand", summand)[::2] == (1, [differ(2, "value")])
    border = [("10:00:01", "(tick)", {}), ("10:00:01", act("ship"), {"weight": "(dec 5.00)", "note": '(str "b")'})]
    assert answers(tmp_path, capsys, monkeypatch, "r4_border", border)[::2] == (0, [])


def unnamed(j, action, subject="agent"):
    return f"entry {j}: no rule and no derived factor names the action {action} of {subject}"


@needs_evaluator
def test_r7_an_action_that_nothing_names(tmp_path, capsys, monkeypatch):
    """R7: an earlier transfer written Transfer, or of the subject Agent, which nothing in the
    specification names, is refused, where the evaluator alone allows the next transfer
    (the total does not count it); written transfer, the next one is blocked. The last
    entry is left alone with --last (no monitor decides on it: NO DECISION, exit code 5),
    and refused without --last."""
    for name, wrong_act, message in (("r7_wrong", act("Transfer"), unnamed(2, "Transfer")),
                                     ("r7_subject", act("transfer", "Agent"), unnamed(2, "transfer", "Agent"))):
        wrong = [("10:00:01", "(tick)", {}), ("10:00:01", wrong_act, {}),
                 ("10:00:01", "(tick)", {}), ("10:00:01", act("transfer"), {})]
        assert answers(tmp_path, capsys, monkeypatch, name, wrong)[::2] == (1, [message])
    right = [("10:00:01", e, {}) for _ in range(2) for e in ("(tick)", act("transfer"))]
    assert answers(tmp_path, capsys, monkeypatch, "r7_right", right)[::2] == (3, [])
    border = [("10:00:01", "(tick)", {}), ("10:00:01", act("Transfer"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "r7_border", border)[::2] == (5, [])
    assert answers(tmp_path, capsys, monkeypatch, "r7_border", border, last=False)[::2] == (
        1, [unnamed(2, "Transfer")])


@needs_evaluator
def test_r7_an_action_named_for_another_subject_or_with_other_arguments(tmp_path, capsys, monkeypatch):
    """The weaker form of R7, a warning: deliver of agent, which the specification names for
    carrier only, and lift without arguments, which it names as lift(3). The answer is the
    one without the warning. deliver of carrier, and lift(4), the same name with another
    value in the same place, are left alone."""
    other = "; they name it for another subject or with other arguments"
    for name, action, message in (("r7_other_subject", act("deliver"), unnamed(1, "deliver") + other),
                                  ("r7_other_arguments", act("lift"), unnamed(1, "lift") + other)):
        wrong = [("10:00:01", action, {}), ("10:00:01", "(tick)", {}), ("10:00:01", act("transfer"), {})]
        assert answers(tmp_path, capsys, monkeypatch, name, wrong)[::2] == (0, ["warning: " + message])
    for name, action in (("r7_right_subject", act("deliver", "carrier")), ("r7_right_arguments", act("(lift (int 4))"))):
        right = [("10:00:01", action, {}), ("10:00:01", "(tick)", {}), ("10:00:01", act("transfer"), {})]
        assert answers(tmp_path, capsys, monkeypatch, name, right)[::2] == (0, [])


@needs_evaluator
def test_r3_the_entry_before_the_action_is_earlier(tmp_path, capsys, monkeypatch):
    """R3, a warning: the rate arrives at 10:00:00 under MAX_AGE 30 SECONDS ON_STALE BLOCK, and
    the sale is recorded at 10:00:45 right after it: the evaluator reads the rate at
    10:00:00, fresh, and allows the sale; the warning says so, and the answer is the one
    without it. With a tick at 10:00:45 the rate is stale and the sale blocked. The same
    seconds are left alone."""
    wrong = [("10:00:00", "(arrive rate)", {"rate": "(dec 5.0)"}), ("10:00:45", act("sell"), {"rate": "(dec 5.0)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r3_wrong", wrong)[::2] == (0, [
        "warning: entry 2: the entry before the action has the time 2026-11-02T10:00:00Z, the action "
        "2026-11-02T10:00:45Z; freshness and windows are read at 2026-11-02T10:00:00Z"])
    right = wrong[:1] + [("10:00:45", "(tick)", {"rate": "(dec 5.0)"})] + wrong[1:]
    assert answers(tmp_path, capsys, monkeypatch, "r3_right", right)[::2] == (3, [])
    border = [("10:00:00", "(arrive rate)", {"rate": "(dec 5.0)"}), ("10:00:00", act("sell"), {"rate": "(dec 5.0)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r3_border", border)[::2] == (0, [])


@needs_evaluator
def test_r5_a_data_name_that_is_not_a_factor(tmp_path, capsys, monkeypatch):
    """R5, a warning: Locked in place of locked, in two entries, gives one line, at the first;
    the door is opened, as without the warning. With locked it is blocked. A value sent
    under a derived name, which the evaluator removes, is left alone."""
    wrong = [("10:00:01", "(tick)", {"Locked": "(bool true)"}), ("10:00:01", act("open"), {"Locked": "(bool true)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r5_wrong", wrong)[::2] == (0, [
        "warning: entry 1: the data name Locked is not a factor of the specification"])
    right = [("10:00:01", "(tick)", {"locked": "(bool true)"}), ("10:00:01", act("open"), {"locked": "(bool true)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r5_right", right)[::2] == (3, [])
    border = [("10:00:01", "(tick)", {"week_sum": "(dec 9.0)"}), ("10:00:01", act("open"), {"week_sum": "(dec 9.0)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r5_border", border)[::2] == (0, [])


@needs_evaluator
def test_r8_an_arrival_of_a_name_that_is_not_a_factor(tmp_path, capsys, monkeypatch):
    """R8, first form, a warning: (arrive Sensor), which is not a factor; the door is closed,
    as without the warning. (arrive sensor) with the sensor true blocks it. An arrival of a
    factor that no derived factor and no MAX_AGE watches (locked) is left alone."""
    wrong = [("10:00:01", "(arrive Sensor)", {}), ("10:00:01", "(tick)", {}), ("10:00:01", act("close"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "r8_wrong", wrong)[::2] == (0, [
        "warning: entry 1: the entry is (arrive Sensor), and Sensor is not a factor of the specification"])
    on = {"sensor": "(bool true)"}
    right = [("10:00:01", "(arrive sensor)", on), ("10:00:01", "(tick)", on), ("10:00:01", act("close"), on)]
    assert answers(tmp_path, capsys, monkeypatch, "r8_right", right)[::2] == (3, [])
    border = [("10:00:01", "(arrive locked)", {}), ("10:00:01", "(tick)", {}), ("10:00:01", act("close"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "r8_border", border)[::2] == (0, [])


@needs_evaluator
def test_r8_a_new_value_without_its_arrival(tmp_path, capsys, monkeypatch):
    """R8, second form, a warning: the sensor becomes true in a tick, not in (arrive sensor),
    so the derived factor RECENT ON ARRIVAL sensor does not see it and the door is closed,
    as without the warning; a new rate in a tick, under MAX_AGE, is the same, and is refused
    at the last action, whose monitor reads the rate (R12). With the arrival the door is
    blocked. A value given in the activation and given again unchanged, and a value that
    changes at its arrival, are left alone."""
    on = {"sensor": "(bool true)"}
    wrong = [("10:00:01", "(tick)", on), ("10:00:05", "(tick)", on), ("10:00:05", act("close"), on)]
    assert answers(tmp_path, capsys, monkeypatch, "r8_new_wrong", wrong)[::2] == (0, [
        "warning: entry 1: sensor has a new value but the entry is not (arrive sensor)"])
    rate = [("10:00:01", "(arrive rate)", {"rate": "(dec 5.0)"}), ("10:00:02", "(tick)", {"rate": "(dec 0.5)"}),
            ("10:00:02", act("sell"), {"rate": "(dec 0.5)"})]
    assert answers(tmp_path, capsys, monkeypatch, "r8_rate_wrong", rate)[::2] == (1, [
        "entry 3: rate has another value than at its last arrival, entry 1"])
    assert answers(tmp_path, capsys, monkeypatch, "r8_rate_tick", rate[:2], last=False)[::2] == (0, [
        "warning: entry 2: rate has a new value but the entry is not (arrive rate)"])
    right = [("10:00:01", "(arrive sensor)", on), ("10:00:05", "(tick)", on), ("10:00:05", act("close"), on)]
    assert answers(tmp_path, capsys, monkeypatch, "r8_new_right", right)[::2] == (3, [])
    off = {"sensor": "(bool false)"}
    border = [("10:00:00", "(activate)", off), ("10:00:00", "(tick)", off), ("10:00:01", "(arrive sensor)", on),
              ("10:00:05", "(tick)", on), ("10:00:05", act("close"), on)]
    assert answers(tmp_path, capsys, monkeypatch, "r8_new_border", border)[::2] == (3, [])


@needs_evaluator
def test_the_checks_come_after_code_4(tmp_path, capsys, monkeypatch):
    """A trace whose times decrease is rejected by the evaluator, exit code 4, with its report,
    and gets no line of the checks, though it has the fault of R4 too."""
    wrong = [("10:00:09", "(tick)", {}), ("10:00:01", act("ship"), {"weight": "(dec 30.0)"})]
    code, out, err = answers(tmp_path, capsys, monkeypatch, "order_wrong", wrong)
    assert (code, err) == (4, []) and "TIME ORDER REJECTED" in out
    right = [("10:00:01", "(tick)", {}), ("10:00:01", act("ship"), {})]
    assert answers(tmp_path, capsys, monkeypatch, "order_right", right)[::2] == (0, [])


@needs_evaluator
def test_the_checks_with_a_kept_translation(tmp_path, capsys, monkeypatch):
    """--core FILE: the exit code, standard output and standard error of every trace of the
    tests of the checks above are the same without FILE, when FILE is written and when it is
    read (the translator then raises). FILE keeps the declared subjects, which R7 reads.

    Wrong implementation on which it fails (run on it): the subjects not kept in FILE, and
    read as none when FILE is used (every action is then refused by R7)."""
    spec = faults_spec(tmp_path)
    for test in (test_r2_the_entry_before_the_action_is_an_event_of_its_total,
                 test_r4_the_entry_before_the_action_and_the_action_differ, test_r7_an_action_that_nothing_names,
                 test_r7_an_action_named_for_another_subject_or_with_other_arguments,
                 test_r3_the_entry_before_the_action_is_earlier, test_r5_a_data_name_that_is_not_a_factor,
                 test_r8_an_arrival_of_a_name_that_is_not_a_factor, test_r8_a_new_value_without_its_arrival):
        test(tmp_path, capsys, monkeypatch)
    traces = sorted(p for p in tmp_path.glob("*.scn") if p.read_text(encoding="utf-8").count("(entry ") > 1)
    assert len(traces) >= 20
    core = tmp_path / "faults.core"
    for scn in traces:
        for more in (["--last"], ["--last", "--json"], []):
            want = check(capsys, spec, scn, *more)
            core.unlink(missing_ok=True)
            assert check(capsys, spec, scn, *more, "--core", core) == want, (scn.name, more)
            assert json.loads(core.read_text(encoding="utf-8"))["subjects"] == ["agent", "carrier"]
            with monkeypatch.context() as m:
                m.setattr(triel, "translate", not_translated)
                assert check(capsys, spec, scn, *more, "--core", core) == want, (scn.name, more)


# --- A hidden character in the data and in the arguments (R9, R10; stage 2.6z) ----------
#
# A string of the data or an argument of an action with a hidden character (hidden_fault of
# triel_to_core.py) looks like another string and is not equal to it. Each rule with a wrong
# trace, the right trace beside it, and a trace that the rule must leave alone. The traces
# are JSON, written with escapes; no hidden character stands in this file as itself.

HIDDEN = """SPECIFICATION hidden VERSION 1.0.0

SUBJECTS {
  agent : SYSTEM
}

TERMS {
  agent MUST_NOT pay WHEN payee == "evil";
  agent MUST_NOT send("evil", 1) WHEN closed;
  agent MUST_NOT convert WHEN order.note == "evil";
  agent MUST_NOT refund WHEN n >= 1;
  agent MUST_NOT move WHEN closed;
  IF country == "evil" THEN agent MUST report;
  agent MUST report UNLESS DEFAULT(code, "x") == "evil" DO agent MUST refund
}

FACTORS {
  payee : String METADATA,
  memo : String METADATA,
  closed : Boolean METADATA,
  country : String METADATA,
  region : String METADATA,
  code : String METADATA,
  order : Record { id : String, note : String } METADATA
}

DERIVED {
  n := COUNT ON agent send("evil", 1) WITHIN 1 HOUR
}

INVARIANTS {
  i : SAFETY : ALWAYS(region != "evil")
}
"""

ZWSP, RLO = chr(0x200B), chr(0x202E)
EVIL = "ev" + ZWSP + "il"
HIDDEN_DATA = {"payee": "x", "memo": "m", "closed": False, "country": "c", "region": "r", "code": "y",
               "order": {"id": "1", "note": "n"}}


def in_string(cp, name, k):
    return f"has the hidden character U+{cp:04X} ({name}) at character {k} of the string"


FAULT = in_string(0x200B, "ZERO WIDTH SPACE", 3)


def json_data(d):
    def value(v):
        if isinstance(v, bool):
            return {"bool": v}
        if isinstance(v, int):
            return {"int": v}
        if isinstance(v, dict):
            return {"record": {k: value(x) for k, x in v.items()}}
        return {"str": v}
    return {k: value(v) for k, v in d.items() if v is not None}


def deed(action, *args):
    """The event of an act of agent: the action without arguments, or with strings and integers."""
    a = action if not args else {"name": action, "args": [{"int": x} if isinstance(x, int) else {"str": x}
                                                          for x in args]}
    return {"kind": "act", "subject": "agent", "action": a, "polarity": "must_not"}


TICK = {"kind": "tick"}


def hidden_trace(tmp_path, name, entries, first=None):
    """A JSON trace of HIDDEN: the activation at 10:00:00 with HIDDEN_DATA changed by first,
    then entries (TIME, EVENT, CHANGES), TIME HH:MM:SS of 2 November 2026 and CHANGES a dict
    over HIDDEN_DATA (None leaves a name out)."""
    spec = tmp_path / "hidden.triel"
    spec.write_text(HIDDEN, encoding="utf-8")
    rows = [("10:00:00", {"kind": "activate"}, first or {})] + list(entries)
    trace = {"scenario": name, "spec": spec.as_posix(),
             "entries": [{"time": f"2026-11-02T{t}Z", "event": e, "data": json_data(dict(HIDDEN_DATA, **c))}
                         for t, e, c in rows]}
    p = tmp_path / f"{name}.json"
    p.write_text(json.dumps(trace), encoding="utf-8")  # ASCII: every hidden character an escape
    return spec, p


def hidden_answers(tmp_path, capsys, monkeypatch, name, entries, first=None, last=True):
    """As answers above, for a trace of HIDDEN: the exit code and the lines of standard error
    without the name of the trace, the same with --json; a refused trace has nothing on
    standard output, any other the output of triel check without the checks of the trace."""
    spec, trace = hidden_trace(tmp_path, name, entries, first)
    more = ["--last"] if last else []
    got = {}
    for form in ([], ["--json"]):
        code, out, err = check(capsys, spec, trace, *more, *form)
        lines = err.splitlines()
        assert all(x.startswith(f"{trace}: ") for x in lines), lines
        with monkeypatch.context() as m:
            m.setattr(triel, "trace_faults", lambda *args: ([], []))
            without = check(capsys, spec, trace, *more, *form)
        assert (code, out) == ((1, "") if code == 1 else without[:2]), (name, form)
        got[tuple(form)] = (code, [x[len(f"{trace}: "):] for x in lines])
    assert got[()] == got[("--json",)], name
    return got[()]


def paid(changes, first=None):
    """A tick and a payment at 10:00:01, both with the changes."""
    return [("10:00:01", TICK, changes), ("10:00:01", deed("pay"), changes)]


@needs_evaluator
def test_r10_a_hidden_character_in_the_data_at_a_path_that_is_read(tmp_path, capsys, monkeypatch):
    """R10 (point 1): a payee with U+200B, which the prohibition of "evil" does not see, is
    refused, where the evaluator alone allows the payment; the payee "evil" is blocked. A
    field that is read (order.note), the activation, the last entry, the condition of IF, of
    UNLESS (with DEFAULT) and the invariant are read too; so is a value sent under a derived
    name that a condition reads, although the evaluator removes it."""
    answer = functools.partial(hidden_answers, tmp_path, capsys, monkeypatch)
    assert answer("d_payee", paid({"payee": EVIL})) == (1, ["entry 1: payee " + FAULT])
    assert answer("d_payee_right", paid({"payee": "evil"})) == (3, [])
    convert = [("10:00:01", TICK, {"order": {"id": "1", "note": EVIL}}),
               ("10:00:01", deed("convert"), {"order": {"id": "1", "note": EVIL}})]
    assert answer("d_field", convert) == (1, ["entry 1: order.note " + FAULT])
    assert answer("d_activation", paid({}), first={"payee": EVIL}) == (1, ["entry 0: payee " + FAULT])
    assert answer("d_activation_right", paid({}), first={"payee": "evil"}) == (0, [])
    late = paid({}) + [("10:00:02", TICK, {"country": EVIL})]
    assert answer("d_last", late, last=False) == (1, ["entry 3: country " + FAULT])
    assert answer("d_last_right", paid({}) + [("10:00:02", TICK, {"country": "z"})], last=False) == (0, [])
    assert answer("d_if", paid({"country": EVIL})) == (1, ["entry 1: country " + FAULT])
    assert answer("d_unless", paid({"code": EVIL})) == (1, ["entry 1: code " + FAULT])
    assert answer("d_invariant", paid({"region": EVIL}), last=False) == (1, ["entry 1: region " + FAULT])
    assert answer("d_invariant_right", paid({"region": "evil"}), last=False) == (6, [])
    derived = [("10:00:01", TICK, {"n": EVIL}), ("10:00:01", deed("refund"), {"n": EVIL})]
    assert answer("d_derived", derived) == (1, ["entry 1: n " + FAULT])
    assert answer("d_derived_right", [("10:00:01", TICK, {"n": "evil"}), ("10:00:01", deed("refund"), {"n": "evil"})]) == (0, [])


@needs_evaluator
def test_r9_a_hidden_character_in_an_argument(tmp_path, capsys, monkeypatch):
    """R9 (point 2): an earlier send of "evil" with U+200B, which the count of send("evil", 1)
    misses, is refused, where the evaluator alone allows the refund; with "evil" the refund
    is blocked. The argument of the last action is checked too, and so is the argument of an
    action that nothing names, after the refusal of R7. TAB and LF are left alone."""
    answer = functools.partial(hidden_answers, tmp_path, capsys, monkeypatch)

    def sent(x, then="refund"):
        return [("10:00:01", TICK, {}), ("10:00:01", deed("send", x, 1), {}), ("10:00:02", TICK, {}),
                ("10:00:02", deed(then), {})]
    assert answer("a_counted", sent(EVIL)) == (1, ["entry 2: argument 1 of agent send " + FAULT])
    assert answer("a_counted_right", sent("evil")) == (3, [])
    assert answer("a_last", sent(EVIL)[:2]) == (1, ["entry 2: argument 1 of agent send " + FAULT])
    assert answer("a_last_right", sent("evil")[:2]) == (0, [])
    other = [("10:00:01", TICK, {}), ("10:00:01", deed("notify", 7, "a" + RLO), {}), ("10:00:02", TICK, {}),
             ("10:00:02", deed("move"), {})]
    assert answer("a_unnamed", other) == (1, [
        "entry 2: no rule and no derived factor names the action notify of agent",
        "entry 2: argument 2 of agent notify " + in_string(0x202E, "RIGHT-TO-LEFT OVERRIDE", 2)])
    assert answer("a_left", sent("ev\til\n")) == (0, [])


@needs_evaluator
def test_r10_leaves_alone_a_path_not_read_nfc_and_other_scripts(tmp_path, capsys, monkeypatch):
    """Point 5: a string at a path that no condition reads (memo, the field order.id beside
    the field order.note that is read) can change no verdict and is left alone; so are a
    payee that is not in NFC and the letters of other scripts. The payee with U+200B beside
    them is refused alone."""
    answer = functools.partial(hidden_answers, tmp_path, capsys, monkeypatch)
    left = {"memo": EVIL, "order": {"id": EVIL, "note": "n"}}
    assert answer("l_not_read", paid(dict(left, payee="evil"))) == (3, [])
    assert answer("l_not_read_wrong", paid(dict(left, payee=EVIL))) == (1, ["entry 1: payee " + FAULT])
    assert answer("l_nfc", paid({"payee": "cafe" + chr(0x301)})) == (0, [])
    assert answer("l_nfc_wrong", paid({"payee": "cafe" + chr(0x301) + ZWSP})) == (
        1, ["entry 1: payee " + in_string(0x200B, "ZERO WIDTH SPACE", 6)])
    assert answer("l_scripts", paid({"payee": chr(0x435) + "vil " + chr(0x898F) + " " + chr(0x1F600)})) == (0, [])


@needs_evaluator
def test_r9_and_r10_lines(tmp_path, capsys, monkeypatch):
    """Point 6: one line for a path, at the first entry with the fault, also when a later entry
    has another one; one line for each argument of each action; within one entry the lines
    of stage 2.6y first, then the arguments in their order, then the data in the alphabetical
    order of the paths; no warning beside a refusal."""
    answer = functools.partial(hidden_answers, tmp_path, capsys, monkeypatch)
    twice = paid({"payee": EVIL}) + [("10:00:02", TICK, {"payee": RLO})]
    assert answer("o_path_once", twice, last=False) == (1, ["entry 1: payee " + FAULT])
    sends = [("10:00:01", TICK, {}), ("10:00:01", deed("send", EVIL, 1), {}),
             ("10:00:02", TICK, {}), ("10:00:02", deed("send", EVIL, 1), {})]
    assert answer("o_each_argument", sends, last=False) == (1, [
        "entry 2: argument 1 of agent send " + FAULT, "entry 4: argument 1 of agent send " + FAULT])
    mixed = [("10:00:01", TICK, {}),
             ("10:00:01", deed("tell", EVIL, RLO), {"payee": EVIL, "country": RLO, "order": {"id": "1", "note": EVIL},
                                                     "Payee": "x"}),
             ("10:00:01", TICK, {})]
    r = in_string(0x202E, "RIGHT-TO-LEFT OVERRIDE", 1)
    assert answer("o_order", mixed, last=False) == (1, [
        "entry 2: no rule and no derived factor names the action tell of agent",
        "entry 2: argument 1 of agent tell " + FAULT, "entry 2: argument 2 of agent tell " + r,
        "entry 2: country " + r, "entry 2: order.note " + FAULT, "entry 2: payee " + FAULT])
    beside_r4 = [("10:00:01", TICK, {}), ("10:00:01", deed("pay"), {"payee": EVIL})]
    assert answer("o_r4", beside_r4) == (1, [
        "entry 2: the entry before the action and the action differ in payee", "entry 2: payee " + FAULT])
    warned = paid({"payee": EVIL, "Payee": "x"})
    assert answer("o_no_warning", warned) == (1, ["entry 1: payee " + FAULT])
    assert answer("o_warning_right", paid({"Payee": "x"})) == (
        0, ["warning: entry 1: the data name Payee is not a factor of the specification"])


@needs_evaluator
def test_r9_and_r10_come_after_code_4(tmp_path, capsys, monkeypatch):
    """A trace with a payee with U+200B whose times decrease keeps code 4, with the report of
    the evaluator, and gets no line of the rule; in time order it is refused."""
    answer = functools.partial(hidden_answers, tmp_path, capsys, monkeypatch)
    wrong = [("10:00:09", TICK, {"payee": EVIL}), ("10:00:01", deed("pay"), {"payee": EVIL})]
    assert answer("c4_wrong", wrong) == (4, [])
    assert answer("c4_right", paid({"payee": EVIL})) == (1, ["entry 1: payee " + FAULT])


@needs_evaluator
def test_r9_and_r10_with_a_kept_translation(tmp_path, capsys, monkeypatch):
    """--core FILE: every trace of the tests of R9 and R10 above gets the same exit code,
    standard output and standard error without FILE, when FILE is written and when it is
    read (the translator then raises)."""
    for test in (test_r10_a_hidden_character_in_the_data_at_a_path_that_is_read, test_r9_a_hidden_character_in_an_argument,
                 test_r10_leaves_alone_a_path_not_read_nfc_and_other_scripts, test_r9_and_r10_lines):
        test(tmp_path, capsys, monkeypatch)
    spec = tmp_path / "hidden.triel"
    traces = sorted(tmp_path.glob("*.json"))
    assert len(traces) >= 30
    core = tmp_path / "hidden.core"
    refused = 0
    for trace in traces:
        for more in (["--last"], ["--last", "--json"], []):
            want = check(capsys, spec, trace, *more)
            refused += want[0] == 1
            core.unlink(missing_ok=True)
            assert check(capsys, spec, trace, *more, "--core", core) == want, (trace.name, more)
            with monkeypatch.context() as m:
                m.setattr(triel, "translate", not_translated)
                assert check(capsys, spec, trace, *more, "--core", core) == want, (trace.name, more)
    assert refused >= 40


# --- What a trace shows itself (R11 to R14; stage 2.6t1) ----------------------------------
#
# A name as an argument that the specification does not declare, an arrival without a value,
# two arrivals at one time and a field that the record type does not declare. Each rule with
# a wrong trace, the right trace beside it, and traces that the rule must leave alone. Every
# trace is run as text and with --json, without --core FILE, when FILE is written and when it
# is read.

SHOWN = """SPECIFICATION shown VERSION 1.0.0

SUBJECTS {
  agent : SYSTEM,
  mallory : PARTY,
  shop : PARTY
}

TERMS {
  agent MUST_NOT pay(mallory) WHEN n >= 1;
  agent MUST_NOT buy WHEN quote > limit;
  shop MUST_NOT buy WHEN limit > 900.0;
  agent MUST_NOT wait WHEN limit > 900.0;
  agent MUST_NOT sell WHEN expired;
  agent MUST_NOT rest WHEN seen AND level > 7;
  agent MUST_NOT send WHEN bill.total > limit;
  agent MUST_NOT ship WHEN DEFAULT(order.flagged, false);
  agent MUST_NOT move WHEN DEFAULT(order.box.shut, false)
}

FACTORS {
  quote : Decimal METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK,
  until : DateTime METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK,
  bill : Record { total : Decimal } METADATA MAX_AGE 60 SECONDS ON_STALE BLOCK,
  level : Integer METADATA MAX_AGE 60 SECONDS ON_STALE USE_LAST,
  limit : Decimal METADATA,
  order : Record { id : Integer, flagged : Optional<Boolean>, box : Optional<Record { shut : Optional<Boolean> }> } METADATA
}

DERIVED {
  n := COUNT ON agent pay(mallory) WITHIN 1 DAY,
  expired := PAST until,
  seen := RECENT ON ARRIVAL level WITHIN 60 SECONDS
}

INVARIANTS {
  i : SAFETY : ALWAYS(true)
}
"""
SHOWN_DATA = {"limit": "(dec 100.0)", "order": "(record (id (int 1)))"}


def shown_answers(tmp_path, capsys, monkeypatch, name, entries, last=True, text=SHOWN):
    """triel check on a trace of text: the activation at 09:00:00 with SHOWN_DATA, then entries
    (TIME, EVENT, CHANGES), TIME HH:MM:SS of 2 November 2026 and CHANGES a dict over SHOWN_DATA
    (None leaves a name out). Returns the exit code and the lines of standard error without the
    name of the trace, which are the same as text and with --json, without --core FILE, when
    FILE is written and when it is read (the translator then raises). A refused trace has
    nothing on standard output; any other has the exit code and the standard output of triel
    check without the checks of the trace."""
    spec, scn, core = tmp_path / "shown.triel", tmp_path / f"{name}.scn", tmp_path / "shown.core"
    spec.write_text(text, encoding="utf-8")

    def data(changes):
        d = dict(SHOWN_DATA, **changes)
        return " ".join(f"({k} {v})" for k, v in d.items() if v is not None)
    scn.write_text(f'(scenario {name} (spec "{spec.as_posix()}")\n' + "\n".join(
        f'  (entry "2026-11-02T{t}Z" {e} (data {data(c)}))'
        for t, e, c in [("09:00:00", "(activate)", {})] + list(entries)) + ")\n", encoding="utf-8")
    got = []
    for form in ([], ["--json"]):
        more = [*(["--last"] if last else []), *form]
        code, out, err = want = check(capsys, spec, scn, *more)
        core.unlink(missing_ok=True)
        assert check(capsys, spec, scn, *more, "--core", core) == want and core.is_file(), (name, more)
        with monkeypatch.context() as m:
            m.setattr(triel, "translate", not_translated)
            assert check(capsys, spec, scn, *more, "--core", core) == want, (name, more)
        with monkeypatch.context() as m:
            m.setattr(triel, "trace_faults", lambda *args: ([], []))
            without = check(capsys, spec, scn, *more)
        assert (code, out) == ((1, "") if code == 1 else without[:2]), (name, more)
        assert all(x.startswith(f"{scn}: ") for x in err.splitlines()), err
        got.append((code, [x[len(f"{scn}: "):] for x in err.splitlines()]))
    assert got[0] == got[1], name
    return got[0]


def done_twice(first, then="(pay (name mallory))", subject="agent"):
    """An action of subject at 10:00:00 and one of agent at 11:00:00, each after its tick."""
    return [("10:00:00", "(tick)", {}), ("10:00:00", act(first, subject), {}),
            ("11:00:00", "(tick)", {}), ("11:00:00", act(then), {})]


def undeclared_name(j, name, k=1, who="agent pay"):
    return f"entry {j}: argument {k} of {who} is the name {name}, which the specification does not declare"


@needs_evaluator
def test_r11_a_name_that_the_specification_does_not_declare(tmp_path, capsys, monkeypatch):
    """R11: an earlier payment to carol, or to Mallory, which the count of pay(mallory) misses,
    is refused, where the evaluator alone allows the next payment; the payment to mallory is
    counted, and the next one blocked. A field that the record does not have, a field of a
    factor that is no record, a derived name and a name with a hidden character are not declared
    either; a subject, a factor and a field of a record, also through an Optional, are."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    assert answer("n_right", done_twice("(pay (name mallory))")) == (3, [])
    for i, name in enumerate(("carol", "Mallory", "order.Flagged", "order.box.id", "order.id.x", "limit.x",
                              "mallory.x", "n")):
        assert answer(f"n_wrong{i}", done_twice(f"(pay (name {name}))")) == (1, [undeclared_name(2, name)])
    odd = "mal" + chr(0x2060) + "lory"
    assert answer("n_hidden", done_twice(f"(pay (name {odd}))")) == (1, [
        undeclared_name(2, odd) + ": the name " + in_string(0x2060, "WORD JOINER", 4)])
    for i, name in enumerate(("shop", "agent", "limit", "quote", "order", "order.id", "order.flagged", "order.box",
                              "order.box.shut")):
        assert answer(f"n_declared{i}", done_twice(f"(pay (name {name}))")) == (0, []), name


@needs_evaluator
def test_r11_every_argument_of_every_action_but_the_last_one(tmp_path, capsys, monkeypatch):
    """R11: one line for each argument, the arguments that are values counted too, of an action
    of any subject and of one that nothing names, after the lines of R7 and R9. With --last the
    last action is left out and keeps NO DECISION, exit code 5; without it, it is refused. A
    string that is no name of the specification is left alone."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    two = done_twice("(pay (name shop) (name carol) (int 1) (name dave))")
    assert answer("a_each", two) == (1, [undeclared_name(2, "carol", 2), undeclared_name(2, "dave", 4)])
    assert answer("a_string", done_twice('(pay (str "carol"))')) == (0, [
        "warning: entry 2: no rule and no derived factor names the action pay of agent; they name it for another "
        "subject or with other arguments"])
    assert answer("a_subject", done_twice("(buy (name carol))", subject="shop")) == (
        1, [undeclared_name(2, "carol", who="shop buy")])
    unnamed = [("10:00:00", "(tick)", {}), ("10:00:00", act(f'(tell (name carol) (str "{EVIL}"))'), {}),
               ("11:00:00", "(tick)", {})]
    assert answer("a_unnamed", unnamed, last=False) == (1, [
        "entry 2: no rule and no derived factor names the action tell of agent",
        "entry 2: argument 2 of agent tell " + FAULT, undeclared_name(2, "carol", who="agent tell")])
    end = done_twice("(pay (name shop))", "(pay (name carol))")
    assert answer("a_last", end) == (5, [])
    assert answer("a_last_without", end, last=False) == (1, [undeclared_name(4, "carol")])
    both = done_twice("(pay (name carol))", "(pay (name carol))")
    assert answer("a_both", both) == (1, [undeclared_name(2, "carol")])
    assert answer("a_both_without", both, last=False) == (1, [undeclared_name(2, "carol"), undeclared_name(4, "carol")])


def no_value(j, name, k):
    return f"entry {j}: {name} has a value, but its last arrival, entry {k}, has none"


def arrived(name, v, action, empty="09:01:20", at="09:01:30"):
    """A value of a factor that arrives at 09:00:10, an entry (arrive name) at empty without it
    (None: no such entry), and an action at at with the value."""
    d = {name: v}
    return [("09:00:10", f"(arrive {name})", d)] + ([] if empty is None else [(empty, f"(arrive {name})", {})]) + [
        (at, "(tick)", d), (at, act(action), d)]


@needs_evaluator
def test_r12_a_value_after_an_arrival_without_one_is_refused(tmp_path, capsys, monkeypatch):
    """R12, the refusal: the quote of 09:00:10 is 80 seconds old at the purchase, and the entry
    (arrive quote) without it makes it look 10 seconds old to the evaluator, which allows the
    purchase; without that entry the purchase is blocked, and with the quote in it, or with an
    arrival of the quote after it, it is allowed. So for a factor of which the monitor reads a
    field and for one that it reads through PAST, with --last and without it, also while the
    value is still fresh by its own arrival, and in a specification without derived factors."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    five, day = "(dec 5.0)", '(time "2026-11-02T12:00:00Z")'
    for name, v, action in (("quote", five, "buy"), ("bill", f"(record (total {five}))", "send"), ("until", day, "sell")):
        wrong = arrived(name, v, action)
        assert answer(f"v_{name}_wrong", wrong) == (1, [no_value(4, name, 2)])
        assert answer(f"v_{name}_all", wrong, last=False) == (1, [no_value(4, name, 2)])
        assert answer(f"v_{name}_stale", arrived(name, v, action, None)) == (3, [])
        again = [("09:01:25", f"(arrive {name})", {name: v})]
        assert answer(f"v_{name}_right", wrong[:2] + again + wrong[2:]) == (0, [])
    assert answer("v_fresh", arrived("quote", five, "buy", "09:00:20", "09:00:30")) == (1, [no_value(4, "quote", 2)])
    assert answer("v_fresh_right", arrived("quote", five, "buy", None, "09:00:30")) == (0, [])
    head, _, tail = SHOWN.partition("DERIVED {")
    plain = "".join(x for x in head.splitlines(True) if not any(w in x for w in ("WHEN n ", "WHEN expired", "WHEN seen")))
    plain += tail.partition("}\n\n")[2]
    for name, v, action in (("quote", five, "buy"), ("bill", f"(record (total {five}))", "send")):
        assert answer(f"v_{name}_plain", arrived(name, v, action), text=plain) == (1, [no_value(4, name, 2)])
        assert answer(f"v_{name}_plain_stale", arrived(name, v, action, None), text=plain) == (3, [])


@needs_evaluator
def test_r12_a_value_after_an_arrival_without_one_is_a_warning(tmp_path, capsys, monkeypatch):
    """R12, the warning, one for each arrival without a value, at the first entry after it that
    has one: before an action whose monitors do not read the factor (another action, the same
    action of another subject), when the action is not the last entry, and for a factor that
    only ON ARRIVAL reads, also when the monitor reads it itself. A trace that a host writes
    when it refuses a reading after a decision (the arrival without a value stands before the
    tick of that decision, a right arrival after it) is allowed. A factor that nothing watches
    and an arrival after which no entry has a value get no line."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    five, q = "(dec 5.0)", {"quote": "(dec 5.0)"}
    assert answer("w_action", arrived("quote", five, "wait")) == (0, ["warning: " + no_value(3, "quote", 2)])
    bought = arrived("quote", five, "buy")
    other = bought[:3] + [("09:01:30", act("buy", "shop"), q)]
    assert answer("w_subject", other) == (0, ["warning: " + no_value(3, "quote", 2)])
    assert answer("w_not_last", bought + [("09:01:31", "(tick)", q)], last=False) == (
        0, ["warning: " + no_value(3, "quote", 2)])
    assert answer("w_level", arrived("level", "(int 5)", "rest")) == (0, ["warning: " + no_value(3, "level", 2)])
    twice = arrived("quote", five, "wait") + [("09:01:40", "(arrive quote)", {}), ("09:01:41", "(arrive limit)", q),
                                              ("09:01:42", "(tick)", q), ("09:01:42", act("wait"), q)]
    assert answer("w_each", twice) == (0, ["warning: " + no_value(3, "quote", 2), "warning: " + no_value(6, "quote", 5)])
    host = [("09:00:10", "(arrive quote)", q), ("09:00:13", "(arrive quote)", {}), ("09:00:15", "(tick)", q),
            ("09:00:15", act("buy"), q), ("09:00:30", "(arrive quote)", q), ("09:00:32", "(tick)", q),
            ("09:00:32", act("buy"), q)]
    assert answer("w_host", host) == (0, ["warning: " + no_value(3, "quote", 2)])
    limit = [("09:00:10", "(arrive limit)", {"limit": None}), ("09:00:20", "(tick)", {}), ("09:00:20", act("wait"), {})]
    assert answer("w_not_watched", limit) == (0, [])
    none = [("09:00:10", "(arrive quote)", q), ("09:00:20", "(arrive quote)", {}), ("09:00:30", "(tick)", {}),
            ("09:00:30", act("wait"), {})]
    assert answer("w_no_value", none) == (0, [])


def another_value(j, name, k):
    return f"entry {j}: {name} has another value than at its last arrival, entry {k}"


@needs_evaluator
def test_r12_an_older_value_after_an_arrival_with_another_one_is_refused(tmp_path, capsys, monkeypatch):
    """R12, the refusal: the quote 5.0 of 09:00:10 is 80 seconds old at the purchase, and the quote
    500.0 that arrived at 09:01:20 makes it look 10 seconds old to the evaluator, which allows the
    purchase; without that arrival the purchase is blocked, and with 500.0 at the purchase, too.
    So for a factor of which the monitor reads a field and for one that it reads through PAST,
    with --last and without it, and while the older value is still fresh by its own arrival."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    five, high = "(dec 5.0)", "(dec 500.0)"
    for name, v, other, action, right in (
            ("quote", five, high, "buy", 3), ("bill", f"(record (total {five}))", f"(record (total {high}))", "send", 3),
            ("until", '(time "2026-11-02T12:00:00Z")', '(time "2026-11-02T08:00:00Z")', "sell", 3)):
        wrong = arrived(name, v, action)
        wrong[1] = ("09:01:20", f"(arrive {name})", {name: other})
        assert answer(f"o_{name}_wrong", wrong) == (1, [another_value(4, name, 2)])
        assert answer(f"o_{name}_all", wrong, last=False) == (1, [another_value(4, name, 2)])
        last = [(t, e, {name: other}) for t, e, _ in wrong[2:]]
        assert answer(f"o_{name}_right", wrong[:2] + last) == (right, [])
    fresh = arrived("quote", five, "buy", "09:00:20", "09:00:30")
    fresh[1] = ("09:00:20", "(arrive quote)", {"quote": high})
    assert answer("o_fresh", fresh) == (1, [another_value(4, "quote", 2)])


@needs_evaluator
def test_r12_an_older_value_that_does_not_decide_keeps_its_answer(tmp_path, capsys, monkeypatch):
    """The same trace before an action whose monitors do not read the factor, for a factor that only
    ON ARRIVAL reads, and before the last action has the warning of R8 alone, as before; so has a
    trace that a host writes for a reading that it got after an earlier decision. One value
    written in two ways is no other value."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    q, high = {"quote": "(dec 5.0)"}, {"quote": "(dec 500.0)"}

    def new(j, name="quote"):
        return f"warning: entry {j}: {name} has a new value but the entry is not (arrive {name})"

    def older(name, v, other, action):
        rows = arrived(name, v, action)
        rows[1] = ("09:01:20", f"(arrive {name})", {name: other})
        return rows
    assert answer("k_action", older("quote", "(dec 5.0)", "(dec 500.0)", "wait")) == (0, [new(3)])
    assert answer("k_level", older("level", "(int 5)", "(int 9)", "rest")) == (0, [new(3, "level")])
    bought = older("quote", "(dec 5.0)", "(dec 500.0)", "buy")
    assert answer("k_not_last", bought + [("09:01:31", "(tick)", q)], last=False) == (0, [new(3)])
    host = [("09:00:10", "(arrive quote)", q), ("09:00:13", "(arrive quote)", high), ("09:00:15", "(tick)", q),
            ("09:00:15", act("buy"), q), ("09:00:30", "(arrive quote)", q), ("09:00:32", "(tick)", q),
            ("09:00:32", act("buy"), q)]
    assert answer("k_host", host) == (0, [new(3)])
    assert answer("k_same", older("quote", "(dec 5.0)", "(dec 5.00)", "buy")) == (0, [])


def left_out(j, name, k):
    return f"entry {j}: {name} has no value, but its last arrival, entry {k}, has one that is still fresh"


def without_derived(text):
    """SHOWN, or a change of it, without its block DERIVED and the three terms that read it."""
    head, _, tail = text.partition("DERIVED {")
    return "".join(x for x in head.splitlines(True) if not any(w in x for w in ("WHEN n ", "expired", "WHEN seen"))) + (
        tail.partition("}\n\n")[2])


def absent(at, tick, action, *between, name="quote", v="(dec 500.0)", acted=None):
    """An arrival of a factor at at, the entries between, and an action after its tick, without it."""
    return [(at, f"(arrive {name})", {name: v}), *between, (tick, "(tick)", {}), (acted or tick, act(action), {})]


@needs_evaluator
def test_r12_no_value_after_an_arrival_with_a_fresh_one_is_refused(tmp_path, capsys, monkeypatch):
    """R12, the refusal: the quote 500.0 arrived ten seconds before the purchase, whose entry has no
    quote. DEFAULT and PRESENT read it as absent and allowed the purchase, without a word; without
    them it was blocked, and with the quote in the entry it is blocked. So for a factor of which the
    monitor reads a field and for one that it reads through PAST, with --last and without it, and by
    the time of the entry before the action, at which the evaluator reads the freshness."""
    for k, c in enumerate(("DEFAULT(quote, 0.0) > limit", "PRESENT(quote) AND quote > limit", "quote > limit")):
        text = SHOWN.replace("quote > limit", c)
        for form, t in (("", text), ("_plain", without_derived(text))):
            answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch, text=t)
            wrong = absent("09:01:20", "09:01:30", "buy")
            assert answer(f"a{k}{form}_fresh", wrong) == (1, [left_out(3, "quote", 1)])
            right = wrong[:1] + [(at, e, {"quote": "(dec 500.0)"}) for at, e, _ in wrong[1:]]
            assert answer(f"a{k}{form}_right", right) == (3, [])
            before = [("09:01:25", "(tick)", {}), ("09:01:25", act("wait"), {})]  # an earlier decision without it
            assert answer(f"a{k}{form}_before", right[:1] + before + right[1:]) == (3, [])
    text = SHOWN.replace("quote > limit", "DEFAULT(quote, 0.0) > limit").replace(
        "bill.total > limit", "DEFAULT(bill.total, 0.0) > limit")
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch, text=text)
    assert answer("a_all", wrong, last=False) == (1, [left_out(3, "quote", 1)])
    late = absent("09:01:20", "09:01:30", "buy", acted="09:05:00")
    assert answer("a_late", late) == (1, [left_out(3, "quote", 1)])
    for name, v, action in (("bill", "(record (total (dec 500.0)))", "send"), ("until", '(time "2026-11-02T08:00:00Z")', "sell")):
        assert answer(f"a_{name}", absent("09:01:20", "09:01:30", action, name=name, v=v)) == (1, [left_out(3, name, 1)])


@needs_evaluator
def test_r12_no_value_where_the_library_leaves_out_a_stale_reading_is_a_warning(tmp_path, capsys, monkeypatch):
    """The library of a host leaves out a reading that is stale by its exact time while the whole
    seconds of the trace show it fresh: at the age of MAX_AGE, with a block DERIVED also one second
    less, and, with that block, a reading older than the activation, whose arrival stands right
    after it, at its time. There the line is a warning; a stale arrival, one without a value, a
    factor that the monitors of the action do not read or that is not under ON_STALE BLOCK, and an
    action before the last entry have none."""
    text = SHOWN.replace("quote > limit", "DEFAULT(quote, 0.0) > limit").replace("AND level > 7", "AND DEFAULT(level, 0) > 7")
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch, text=text)
    plain = functools.partial(answer, text=without_derived(text))

    def line(j=3, k=1):
        return left_out(j, "quote", k)
    for age, tick in ((58, "09:02:18"), (59, "09:02:19"), (60, "09:02:20"), (61, "09:02:21")):
        rows = absent("09:01:20", tick, "buy")
        some = (0, ["warning: " + line()]) if age < 61 else (0, [])
        assert answer(f"e{age}", rows) == ((1, [line()]) if age < 59 else some)
        assert plain(f"e{age}_plain", rows) == ((1, [line()]) if age < 60 else some)
    first = absent("09:00:00", "09:00:30", "buy")
    assert answer("f_first", first) == (0, ["warning: " + line()])
    assert plain("f_first_plain", first) == (1, [line()])
    other = ("09:00:00", "(arrive bill)", {"quote": "(dec 500.0)", "bill": "(record (total (dec 5.0)))"})
    assert answer("f_other", [other[:2] + ({"bill": other[2]["bill"]},)] + first) == (0, ["warning: " + line(4, 2)])
    assert answer("f_second", first[:1] + first) == (1, [line(4, 2)])
    assert answer("f_tick", [("09:00:00", "(tick)", {})] + first) == (1, [line(4, 2)])
    assert answer("n_action", absent("09:01:20", "09:01:30", "wait")) == (0, [])
    assert answer("n_level", absent("09:01:20", "09:01:30", "rest", name="level", v="(int 9)")) == (0, [])
    assert answer("n_none", [("09:01:20", "(arrive quote)", {})] + absent("", "09:01:30", "buy")[1:]) == (0, [])
    assert answer("n_not_last", absent("09:01:20", "09:01:30", "buy") + [("09:01:31", "(tick)", {})], last=False) == (0, [])


def one_time(j, name, k):
    return (f"warning: entry {j}: the entry is (arrive {name}) with the time of entry {k}, and the two differ "
            f"in {name}")


@needs_evaluator
def test_r13_two_arrivals_at_one_time(tmp_path, capsys, monkeypatch):
    """R13, a warning: two quotes arrive at 09:00:10, 500.0 and 5.0, and the later one in the
    file decides, so the purchase is allowed in one order and blocked in the other. One line for
    each pair, also with other entries between the two, when only one of them has a value, and
    for a factor that only ON ARRIVAL reads. One value written in two ways, two arrivals without
    a value, two times and a factor that nothing watches are left alone."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    ten, end = "09:00:10", "09:00:20"

    def two(name, *values, action="buy", between=()):
        rows = [(ten, f"(arrive {name})", {name: v}) for v in values]
        d = rows[-1][2]
        return rows[:1] + list(between) + rows[1:] + [(end, "(tick)", d), (end, act(action), d)]
    assert answer("t_wrong", two("quote", "(dec 500.0)", "(dec 5.0)")) == (0, [one_time(2, "quote", 1)])
    assert answer("t_order", two("quote", "(dec 5.0)", "(dec 500.0)")) == (3, [one_time(2, "quote", 1)])
    assert answer("t_three", two("quote", "(dec 5.0)", "(dec 500.0)", "(dec 5.0)")) == (
        0, [one_time(2, "quote", 1), one_time(3, "quote", 2)])
    assert answer("t_between", two("quote", "(dec 500.0)", "(dec 5.0)", between=[
        (ten, "(tick)", {"quote": "(dec 500.0)"}), (ten, "(arrive limit)", {"quote": "(dec 500.0)"})])) == (
        0, [one_time(4, "quote", 1)])
    assert answer("t_first_none", two("quote", None, "(dec 5.0)")) == (0, [one_time(2, "quote", 1)])
    assert answer("t_second_none", two("quote", "(dec 5.0)", None, action="wait")) == (0, [one_time(2, "quote", 1)])
    assert answer("t_record", two("bill", "(record (total (dec 500.0)))", "(record (total (dec 5.0)))", action="send")) == (
        0, [one_time(2, "bill", 1)])
    assert answer("t_level", two("level", "(int 9)", "(int 5)", action="rest")) == (0, [one_time(2, "level", 1)])
    assert answer("t_level_right", two("level", "(int 5)", "(int 5)", action="rest")) == (0, [])
    assert answer("t_one_value", two("quote", "(dec 5.00)", "(dec 5.0)")) == (0, [])
    assert answer("t_none", two("quote", None, None, action="wait")) == (0, [])
    assert answer("t_not_watched", two("limit", "(dec 50.0)", "(dec 60.0)", action="wait")) == (0, [])
    q = {"quote": "(dec 5.0)"}
    assert answer("t_two_times", [("09:00:09", "(arrive quote)", {"quote": "(dec 500.0)"}), (ten, "(arrive quote)", q),
                                  (end, "(tick)", q), (end, act("buy"), q)]) == (0, [])


def no_field(j, path):
    return f"warning: entry {j}: the data name {path} is not a field of its record type"


@needs_evaluator
def test_r14_a_field_that_the_record_type_does_not_declare(tmp_path, capsys, monkeypatch):
    """R14, a warning: the field Flagged of an order is not the Optional field flagged, which is
    then absent, and DEFAULT(order.flagged, false) allows the shipment; with flagged it is
    blocked. So for a field of a record inside it. One line for a path, at the first entry that
    has it, also when no condition of the action reads the factor; nothing for what stands
    inside such a field, for a record without its Optional fields, and for a record that is no
    factor, which has the line of R5."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)

    def moved(fields, action="ship", name="order"):
        d = {name: f"(record (id (int 1)) {fields})"}
        return [("10:00:00", "(tick)", d), ("10:00:00", act(action), d)]
    yes = "(bool true)"
    assert answer("f_wrong", moved(f"(Flagged {yes})")) == (0, [no_field(1, "order.Flagged")])
    assert answer("f_right", moved(f"(flagged {yes})")) == (3, [])
    assert answer("f_inside", moved(f"(box (record (Shut {yes})))", "move")) == (0, [no_field(1, "order.box.Shut")])
    assert answer("f_inside_right", moved(f"(box (record (shut {yes})))", "move")) == (3, [])
    assert answer("f_box", moved(f"(Box (record (Shut {yes})))", "move")) == (0, [no_field(1, "order.Box")])
    assert answer("f_not_read", moved(f"(Flagged {yes})", "wait")) == (0, [no_field(1, "order.Flagged")])
    assert answer("f_left", moved("")) == (0, [])
    assert answer("f_no_factor", moved(f"(Flagged {yes})", name="Order")) == (0, [
        "warning: entry 1: the data name Order is not a factor of the specification"])
    later = moved("") + [("10:00:01", "(tick)", {"order": f"(record (id (int 1)) (b {yes}) (a {yes}))"}),
                         ("10:00:02", "(tick)", {"order": f"(record (id (int 1)) (a {yes}) (c {yes}))"})]
    assert answer("f_first", later, last=False) == (0, [
        no_field(3, "order.a"), no_field(3, "order.b"), no_field(4, "order.c")])


@needs_evaluator
def test_r11_to_r14_lines(tmp_path, capsys, monkeypatch):
    """Within one entry the lines of today come first, then those of R12, R13 and R14, each kind
    in the alphabetical order of the names; an earlier entry comes first, whatever the rule; no
    warning stands beside a refusal; and a trace that the evaluator rejects, exit code 4, gets
    none of the lines."""
    answer = functools.partial(shown_answers, tmp_path, capsys, monkeypatch)
    ten, q = "09:00:10", {"quote": "(dec 500.0)"}
    odd = {"quote": "(dec 5.0)", "level": "(int 5)", "bill": "(record (total (dec 5.0)))", "Quote": "(dec 5.0)",
           "order": "(record (id (int 1)) (Flagged (bool true)))"}
    many = [(ten, "(arrive bill)", {}), (ten, "(arrive level)", {}), (ten, "(arrive quote)", q), (ten, "(arrive quote)", odd)]
    lines = ["warning: entry 4: the data name Quote is not a factor of the specification",
             "warning: entry 4: bill has a new value but the entry is not (arrive bill)",
             "warning: entry 4: level has a new value but the entry is not (arrive level)",
             "warning: " + no_value(4, "bill", 1), "warning: " + no_value(4, "level", 2), one_time(4, "quote", 3),
             no_field(4, "order.Flagged")]
    assert answer("l_order", many, last=False) == (0, lines)
    named = [("10:00:00", "(tick)", odd), ("10:00:00", act("(pay (name carol))"), odd)]
    assert answer("l_refused", many + named + [("10:00:01", "(tick)", odd)], last=False) == (
        1, [undeclared_name(6, "carol")])
    first = done_twice("(pay (name carol))", f'(pay (str "{EVIL}"))')
    assert answer("l_entries", first) == (1, [undeclared_name(2, "carol"), "entry 4: argument 1 of agent pay " + FAULT])
    early = [("10:00:09", "(tick)", odd), ("10:00:01", act("(pay (name carol))"), odd), ("10:00:10", "(tick)", odd)]
    assert answer("l_code_4", early) == (4, [])
    assert answer("l_code_4_right", early[:1] + [("10:00:09", act("(pay (name carol))"), odd)] + early[2:]) == (
        1, [undeclared_name(2, "carol")])
