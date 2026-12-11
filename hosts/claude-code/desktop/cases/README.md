# The cases of the example of a desktop

Cases in the form of `parser/host_cases` (its README says what the keys of `NAME.json` mean): what a host knows at one decision, given to the library of a host, `parser/triel_host.py`, and the trace that the library builds given to `triel check --last`. Each case is `NAME.json` and `NAME.expected`; its specification is a file of `../specs`, named by the key `"spec"` of `NAME.json` (`"spec": "pay66.triel"`), or `NAME.triel` in this folder if there were one (no case has its own).

Run from the root of the repository:

```bash
python3 hosts/claude-code/desktop/cases/run.py --evaluator evaluator/triel-eval [NAME ...]
```

One line per case, `ok NAME` or `FAIL NAME: ...`, and a last line `N cases, F failed`.

Every `NAME.expected` was written by hand, from the specification, `formal/core/CORE.md` and the header of the library, before the first run of its case; the comment at its top gives the trace and the reasoning. A study of the maintainers, which wrote the cases, reports that no expected file changed after its first commit, and that one input of a case, `price8_notify_unseen_path.json`, was corrected after its first run.

## What `run.py` changes

`run.py` is a copy of `parser/host_cases/run.py`, as it was when the cases were written, with these changes and no other:

1. The folder of the library: `ROOT = HERE.parents[3]` and `PARSER = ROOT / "parser"`, in place of `PARSER = HERE.parents[1] / "parser"`.
2. The specification of a case: `NAME.triel` in this folder if it exists, else the file of `../specs` that the key `"spec"` of `NAME.json` names. `parser/host_cases/run.py` reads `NAME.triel` only.
3. The specification that the trace names: the path of that file from the root, `hosts/claude-code/desktop/specs/FILE` (or `hosts/claude-code/desktop/cases/NAME.triel`), in place of `parser/host_cases/NAME.triel`; `triel check` refuses a trace that names another specification.
4. The list of the cases: the files `*.expected` of this folder, in place of `*.triel`.
5. The text at the top of the file says these things.

The cases call the library with answers written in the case; the host module, `../screen_host.py`, is not called here. `../test_desktop.py` checks that the host module gives these answers on the fake desktop, and `../e2e/run_e2e.py` runs the gate with it.

## The cases

The names begin with the demonstration: `pay66_` (a payment mandate), `backup69_` (a backup kept for its term), `price8_` (the prices of a shop). After it, `a_` marks design A (one action per tool, `../specs/*_a.triel`) and `c_` design C (the tools are the effects, `../specs/*_c.triel`); the others are design B (`../specs/pay66.triel`, `backup69.triel`, `price8.triel`), or one of the small specifications written for one question.

| Cases | What they show |
| --- | --- |
| `pay66_click_pay_allowed`, `pay66_over_daily_limit_held`, `pay66_not_approved_unlisted_held`, `pay66_approve_button_held`, `pay66_other_app_in_front_held` | the terms of the payment on the action `pay`, whatever the path to it |
| `pay66_unknown_target_held`, `backup69_unknown_target_held`, `price8_unknown_target_held`, `pay66_a_unknown_target_held` | a call whose target the host module cannot tell is held by a term |
| `pay66_revocation_unknown_held`, `backup69_retention_unknown_held`, `price8_delta_unknown_held` | unknown is not no: a factor without a value blocks where `false` would allow |
| `pay66_stale_screen_holds_step`, `pay66_screen_reading_at_max_age_allowed`, `pay66_fresh_screen_step_allowed`, `pay66_stale_screen_look_allowed` | the factor of the screen under `MAX_AGE 10 SECONDS ON_STALE BLOCK` |
| `pay66_two_readings_one_time_held`, `pay66_reading_from_future_held`, `pay66_screen_value_without_time_held` | the clock of the server against the clock of the gate |
| `pay66_a_click_pay_allowed`, `pay66_a_key_other_path_held`, `pay66_a_tool_without_terms`, `pay66_a_forgotten_path_allows`, `backup69_a_click_delete_held`, `backup69_a_click_step_allowed`, `price8_a_key_other_path_held` | design A |
| `pay66_total_by_action_held`, `pay66_a_total_over_clicks_held` | a total that the specification computes, over `pay` and over `click` |
| `pay66_c_pay_allowed`, `pay66_c_over_daily_limit_held`, `backup69_c_delete_allowed`, `backup69_c_retention_not_ended_held`, `price8_c_big_change_held`, `price8_c_small_change_allowed` | design C |
| `backup69_delete_allowed`, `backup69_retention_not_ended_held`, `backup69_no_deletion_request_held` | the terms of the deletion |
| `backup69_clock_set_forward_allows` | the term of a backup is read against the clock of the host: with that clock set forward, the deletion that `backup69_retention_not_ended_held` holds is allowed |
| `backup69_args_enumerated_no_decision`, `backup69_args_listed_backup_held` | the identifier of the backup as an argument of the action: arguments enumerate |
| `price8_small_change_allowed`, `price8_big_change_held`, `price8_big_change_approved_allowed`, `price8_campaign_over_budget_held`, `price8_campaign_within_budget_allowed` | the terms of the price and of the campaign |
| `price8_notify_unseen_path` | `NOTIFY` in the report, for a change made on a path that the gate does not see |
