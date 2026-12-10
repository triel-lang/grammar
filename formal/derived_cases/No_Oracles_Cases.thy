(*  Title:      No_Oracles_Cases.thy
    Purpose:    No lemma of TRIEL_Derived_Cases depends on an oracle.
    SPDX-License-Identifier: Apache-2.0

Written by tools/derived_cases_to_isabelle.py with TRIEL_Derived_Cases.thy; do not edit it.
The ML block below takes the lemmas of the list, which are the lemmas case_NAME of
TRIEL_Derived_Cases.thy. The build fails if the named facts that the theory
TRIEL_Derived_Cases introduces itself are not exactly these lemmas, or if a theorem of one
of them depends on an oracle (an unfinished proof, or a result of evaluation by the code
generator, as by eval, is one). It fails too if the theory Literal_Equal has no named fact,
or if one of its named facts (the code equations that the lemmas use) depends on an
oracle. One line per lemma and their number are exported to output/no_oracles_cases.txt.
Run, from the root of the repository:

  isabelle build -e -v -d formal/core -D formal/derived_cases
*)

theory No_Oracles_Cases
  imports TRIEL_Derived_Cases
begin

ML \<open>
local
  val lemmas = [
    "case_count_one_trade",
    "case_decided_before_window",
    "case_empty_table",
    "case_executed_after_window_inside",
    "case_executed_after_window_outside",
    "case_grace_after_end",
    "case_grace_reset",
    "case_invariants_calendar",
    "case_limit_day_total",
    "case_limit_midnight_calendar",
    "case_limit_midnight_sliding",
    "case_limit_sent_total",
    "case_limit_stale_amount",
    "case_limit_unknown_amount",
    "case_overlap_60s",
    "case_phases",
    "case_sent_undeclared",
    "case_sequential_60s",
    "case_sum_window",
    "case_transfers"
  ]

  fun ancestor name =
    (case filter (fn t => Context.theory_long_name t = name) (Theory.ancestors_of \<^theory>) of
      [t] => t
    | _ => error ("No theory " ^ name ^ " among the ancestors of No_Oracles_Cases"))

  (* The named facts introduced by a theory itself, without concealed ones. *)
  fun own_facts thy =
    Facts.dest_static false (map Global_Theory.facts_of (Theory.parents_of thy))
      (Global_Theory.facts_of thy)
    |> map #1 |> sort_strings

  val theory_name = "TRIEL_Derived_Cases.TRIEL_Derived_Cases"
  val thy = ancestor theory_name
  val own = own_facts thy
  val qualify = prefix (Long_Name.base_name theory_name ^ ".")
  val listed = sort_strings (map qualify lemmas)
  val _ =
    if own = listed then ()
    else error ("The named facts of " ^ theory_name ^ " are not the lemmas of the list: " ^
      commas own ^ " / " ^ commas listed)

  fun oracle_names oracles = distinct (op =) (map (fn ((oracle, _), _) => oracle) oracles)

  val bad =
    lemmas |> map_filter (fn name =>
      (case oracle_names (Thm_Deps.all_oracles (Global_Theory.get_thms thy (qualify name))) of
        [] => NONE
      | oracles => SOME ("Lemma " ^ name ^ " depends on an oracle: " ^ commas oracles)))
  val _ =
    if null bad then ()
    else error (cat_lines ("Lemmas of TRIEL_Derived_Cases that depend on an oracle:" :: bad))

  (* The code equations of Literal_Equal: every named fact of the theory, without oracles. *)
  val literal_thy = ancestor "TRIEL_Derived_Cases.Literal_Equal"
  val literal_facts = own_facts literal_thy
  val _ = if null literal_facts then error "Literal_Equal has no named fact" else ()
  val literal_bad =
    literal_facts |> map_filter (fn name =>
      (case oracle_names (Thm_Deps.all_oracles (Global_Theory.get_thms literal_thy name)) of
        [] => NONE
      | oracles => SOME ("Fact " ^ name ^ " depends on an oracle: " ^ commas oracles)))
  val _ =
    if null literal_bad then ()
    else error (cat_lines ("Facts of Literal_Equal that depend on an oracle:" :: literal_bad))

  val text =
    cat_lines (map (fn name => name ^ ": without oracles") lemmas) ^
    "\nLemmas without oracles: " ^ string_of_int (length lemmas) ^ "\n"
in
  val _ = writeln text
  val _ = Export.export \<^theory> (Path.binding0 (Path.basic "no_oracles_cases.txt")) [XML.Text text]
end
\<close>

end
