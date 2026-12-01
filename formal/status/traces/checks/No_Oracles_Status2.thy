(*  Title:      No_Oracles_Status2.thy
    Purpose:    No named theorem of TRIEL_Status2_Defs, TRIEL_Status2_Traces and
                TRIEL_Status2_Arrival depends on an oracle, except the equations of the Quickcheck
                generators that Isabelle/HOL generates for a datatype, and TRIEL_Status2_Traces
                and TRIEL_Status2_Arrival add no axiom and no constant. Otherwise a copy of
                formal/checks/No_Oracles.thy. Written by the maintainers; its SHA-256 is
                checked in .github/workflows/status.yml.
*)

theory No_Oracles_Status2
  imports
    TRIEL_Status2.TRIEL_Status2_Defs
    TRIEL_Status2.TRIEL_Status2_Traces
    TRIEL_Status2.TRIEL_Status2_Arrival
begin

ML \<open>
local
  val checked_names =
    ["TRIEL_Status2.TRIEL_Status2_Defs", "TRIEL_Status2.TRIEL_Status2_Traces", "TRIEL_Status2.TRIEL_Status2_Arrival"]

  (* The three theories of TRIEL_Status2 that hold named facts; TRIEL_Status2_Statements has
     only unnamed lemmas. *)
  val theories =
    Theory.ancestors_of \<^theory>
    |> filter (member (op =) checked_names o Context.theory_long_name)
    |> sort_by Context.theory_long_name
  val _ =
    if length theories <> length checked_names
    then error "Not all of TRIEL_Status2_Defs, _Traces, _Arrival among the ancestors of No_Oracles_Status2"
    else ()

  (* The named facts introduced by the theory itself, without concealed ones. The
     theorems are stored without their theory and are transferred to this one. *)
  fun own_facts thy =
    Facts.dest_static false (map Global_Theory.facts_of (Theory.parents_of thy))
      (Global_Theory.facts_of thy)
    |> map (apsnd (map (Thm.transfer \<^theory>)))

  fun oracle_names oracles = distinct (op =) (map (fn ((oracle, _), _) => oracle) oracles)

  (* The equations of the Quickcheck generators of a datatype T of the theory, which
     HOL asserts with the oracle Pure.skip_proof: the name, the datatype and the set of
     oracles must all be as stated. *)
  fun quickcheck_equations thy (fact, ths) =
    (case Long_Name.explode fact of
      [b, tname, c, "simps"] =>
        b = Long_Name.base_name (Context.theory_long_name thy) andalso
        (c = "full_exhaustive_" ^ tname orelse c = "narrowing_" ^ tname) andalso
        Sign.declared_tyname thy (Long_Name.implode [b, tname]) andalso
        is_some (Ctr_Sugar.ctr_sugar_of_global thy (Long_Name.implode [b, tname])) andalso
        oracle_names (Thm_Deps.all_oracles ths) = ["Pure.skip_proof"]
    | _ => false)

  type result = {name: string, checked: int, bad: string list, excluded: string list}

  (* The facts of the theory that depend on an oracle, with the oracles. One traversal
     for the whole theory; the facts are traversed one by one only to name them. *)
  fun check thy : result =
    let
      val name = Context.theory_long_name thy
      val (excluded, facts) = List.partition (quickcheck_equations thy) (own_facts thy)
      val n = length facts
      val _ = if n = 0 then error ("Theory " ^ name ^ " has no named fact that is checked") else ()
      val bad =
        if null (Thm_Deps.all_oracles (maps #2 facts)) then []
        else
          facts |> map_filter (fn (fact, ths) =>
            (case oracle_names (Thm_Deps.all_oracles ths) of
              [] => NONE
            | oracles => SOME ("Fact " ^ fact ^ " depends on an oracle: " ^ commas oracles)))
    in {name = name, checked = n, bad = bad, excluded = map #1 excluded} end

  (* Every theory is checked before the build fails, so that the error names every
     fact that depends on an oracle. *)
  val results = map check theories
  val bad = maps #bad results
  val _ =
    if null bad then ()
    else error (cat_lines ("Named facts of TRIEL_Status2 that depend on an oracle:" :: bad))

  (* TRIEL_Status2_Traces and TRIEL_Status2_Arrival add no axiom (a definition is an axiom
     too) and no constant: they hold theorems only. *)
  val session_written = ["TRIEL_Status2.TRIEL_Status2_Traces", "TRIEL_Status2.TRIEL_Status2_Arrival"]
  fun added thy =
    let
      val pfx = Long_Name.base_name (Context.theory_long_name thy) ^ "."
      val axs = Theory.all_axioms_of thy |> map #1 |> filter (String.isPrefix pfx)
      val cs = #constants (Consts.dest (Sign.consts_of thy)) |> map #1 |> filter (String.isPrefix pfx)
    in map (prefix "axiom ") axs @ map (prefix "constant ") cs end
  val new_things =
    theories |> filter (member (op =) session_written o Context.theory_long_name) |> maps added
  val _ =
    if null new_things then ()
    else error (cat_lines ("TRIEL_Status2_Traces and TRIEL_Status2_Arrival must add no axiom and no constant:" :: new_things))

  val total = fold (Integer.add o #checked) results 0
  val total_excluded = fold (Integer.add o length o #excluded) results 0
  fun excluded_lines ({name, excluded, ...}: result) =
    ("  " ^ name ^ ": " ^ string_of_int (length excluded) ^ " excluded") ::
      map (prefix "    ") excluded
  val text =
    cat_lines (map (fn {name, checked, ...} => name ^ ": " ^ string_of_int checked ^ " facts")
      results) ^
    "\n\nTRIEL_Status2_Traces and TRIEL_Status2_Arrival add no axiom and no constant.\nNamed facts of TRIEL_Status2 without oracles: " ^ string_of_int total ^
      " (excluded: " ^ string_of_int total_excluded ^
      " Quickcheck generator facts with Pure.skip_proof)\n" ^
    "\nExcluded: the equations of the Quickcheck generators (full_exhaustive, narrowing) that\n" ^
    "Isabelle/HOL generates for a datatype of the theory and asserts with the oracle\n" ^
    "Pure.skip_proof; the set of oracles of each is exactly {Pure.skip_proof}.\n" ^
    cat_lines (maps excluded_lines results) ^ "\n"
in
  val _ = writeln text
  val _ = Export.export \<^theory> (Path.binding0 (Path.basic "no_oracles_status2.txt")) [XML.Text text]
end
\<close>

end
