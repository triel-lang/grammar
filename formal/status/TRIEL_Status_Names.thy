(*  Title:      TRIEL_Status_Names.thy
    Purpose:    Part 1 of the statuses of facts, values and statuses on one state: the
                theorems about the definitions of TRIEL_Status_Defs, each with the name and
                the statement that TRIEL_Status_Statements restates, and their probes.
                The theory defines nothing; every lemma has a proof.
*)

theory TRIEL_Status_Names
  imports TRIEL_Status_Defs
begin

section \<open>The earlier language inside the extended one\<close>

text \<open>A condition of the core, embedded by XBase, has in every extended state the value it
  has in the core. This holds by the definition of xeval and is stated for completeness.\<close>

theorem status_conservative: "xeval (XBase e) (\<sigma>, \<tau>) = eval e \<sigma>"
  by simp

theorem lower_XBase: "lower (XBase e) = e"
  by simp

text \<open>A condition without a status atom is a condition of the core, whatever the statuses
  are: lower maps it to the core, and its value does not depend on the second component.\<close>

theorem status_free_conservative: "status_free \<phi> \<Longrightarrow> xeval \<phi> (\<sigma>, \<tau>) = eval (lower \<phi>) \<sigma>"
  by (induction \<phi>) simp_all


section \<open>Two independent variables\<close>

text \<open>The side-effect condition, for an arbitrary step g with arbitrary projections pv and
  ps: the execution of every list of commands is the pair of the two projected executions
  exactly when every single command acts by its two projections only, that is, has no side
  effect.\<close>

theorem factorization_iff_no_side_effects:
  "(\<forall>cs \<xi>. fold g cs \<xi> = (exec_v (concat (map pv cs)) (fst \<xi>), exec_s (concat (map ps cs)) (snd \<xi>)))
   \<longleftrightarrow> (\<forall>c \<xi>. g c \<xi> = (exec_v (pv c) (fst \<xi>), exec_s (ps c) (snd \<xi>)))"
proof
  assume lists: "\<forall>cs \<xi>. fold g cs \<xi> =
    (exec_v (concat (map pv cs)) (fst \<xi>), exec_s (concat (map ps cs)) (snd \<xi>))"
  show "\<forall>c \<xi>. g c \<xi> = (exec_v (pv c) (fst \<xi>), exec_s (ps c) (snd \<xi>))"
  proof (intro allI)
    fix c \<xi>
    from lists[rule_format, of "[c]" \<xi>]
    show "g c \<xi> = (exec_v (pv c) (fst \<xi>), exec_s (ps c) (snd \<xi>))"
      by simp
  qed
next
  assume single: "\<forall>c \<xi>. g c \<xi> = (exec_v (pv c) (fst \<xi>), exec_s (ps c) (snd \<xi>))"
  have "fold g cs \<xi> = (exec_v (concat (map pv cs)) (fst \<xi>), exec_s (concat (map ps cs)) (snd \<xi>))"
    for cs \<xi>
  proof (induction cs arbitrary: \<xi>)
    case Nil
    show ?case by (simp add: exec_v_def exec_s_def)
  next
    case (Cons c cs)
    show ?case by (simp add: Cons.IH single[rule_format, of c \<xi>] exec_v_def exec_s_def)
  qed
  then show "\<forall>cs \<xi>. fold g cs \<xi> =
    (exec_v (concat (map pv cs)) (fst \<xi>), exec_s (concat (map ps cs)) (snd \<xi>))"
    by simp
qed

text \<open>The same holds for steps of any kind on a pair of any two components, not only for
  lists of assignments of constants: the execution of every list is a pair of two independent
  executions exactly when every single step acts on each component independently of the
  other.\<close>

lemma two_independent_variables_iff:
  "(\<exists>a b. \<forall>cs \<xi>. fold g cs \<xi> = (fold a cs (fst \<xi>), fold b cs (snd \<xi>)))
   \<longleftrightarrow> (\<exists>a b. \<forall>c \<xi>. g c \<xi> = (a c (fst \<xi>), b c (snd \<xi>)))"
proof
  assume "\<exists>a b. \<forall>cs \<xi>. fold g cs \<xi> = (fold a cs (fst \<xi>), fold b cs (snd \<xi>))"
  then show "\<exists>a b. \<forall>c \<xi>. g c \<xi> = (a c (fst \<xi>), b c (snd \<xi>))"
  proof (elim exE)
    fix a b
    assume lists: "\<forall>cs \<xi>. fold g cs \<xi> = (fold a cs (fst \<xi>), fold b cs (snd \<xi>))"
    have single: "g c \<xi> = (a c (fst \<xi>), b c (snd \<xi>))" for c \<xi>
      using lists[rule_format, of "[c]" \<xi>] by simp
    show ?thesis
      by (rule exI[of _ a], rule exI[of _ b], intro allI, rule single)
  qed
next
  assume "\<exists>a b. \<forall>c \<xi>. g c \<xi> = (a c (fst \<xi>), b c (snd \<xi>))"
  then show "\<exists>a b. \<forall>cs \<xi>. fold g cs \<xi> = (fold a cs (fst \<xi>), fold b cs (snd \<xi>))"
  proof (elim exE)
    fix a b
    assume single: "\<forall>c \<xi>. g c \<xi> = (a c (fst \<xi>), b c (snd \<xi>))"
    have lists: "fold g cs \<xi> = (fold a cs (fst \<xi>), fold b cs (snd \<xi>))" for cs \<xi>
    proof (induction cs arbitrary: \<xi>)
      case Nil
      show ?case by simp
    next
      case (Cons c cs)
      show ?case by (simp add: Cons.IH single[rule_format, of c \<xi>])
    qed
    show ?thesis
      by (rule exI[of _ a], rule exI[of _ b], intro allI, rule lists)
  qed
qed

text \<open>The step of the extended language meets the condition: every command, Joint included,
  acts on the values by its value projection and on the statuses by its status projection.\<close>

lemma xstep_projections: "xstep c \<xi> = (exec_v (vpart1 c) (fst \<xi>), exec_s (spart1 c) (snd \<xi>))"
  by (cases c) (simp_all add: exec_v_def exec_s_def)

lemma fold_xstep:
  "fold xstep cs \<xi> =
     (exec_v (concat (map vpart1 cs)) (fst \<xi>), exec_s (concat (map spart1 cs)) (snd \<xi>))"
  by (rule factorization_iff_no_side_effects[THEN iffD2, rule_format]) (intro allI xstep_projections)

text \<open>So the execution of a list of commands on a pair is the pair of two executions: the
  value commands on the values and the status commands on the statuses. Joint is no exception:
  it is the two assignments SetVal and SetStat written as one command.\<close>

theorem exec_factorizes: "exec cs (\<sigma>, \<tau>) = (exec_v (vpart cs) \<sigma>, exec_s (spart cs) \<tau>)"
  by (simp add: exec_def vpart_def spart_def fold_xstep)

text \<open>The commands of one variable are not seen by the formulas of the other.\<close>

theorem status_free_ignores_status_cmds:
  "status_free \<phi> \<Longrightarrow> vpart cs = vpart cs' \<Longrightarrow> xeval \<phi> (exec cs \<xi>) = xeval \<phi> (exec cs' \<xi>)"
  by (cases \<xi>) (simp add: exec_factorizes status_free_conservative)

theorem value_cmds_keep_status:
  "spart cs = [] \<Longrightarrow> xeval (XStatus m k) (exec cs \<xi>) = xeval (XStatus m k) \<xi>"
  by (cases \<xi>) (simp add: exec_factorizes exec_s_def)


section \<open>Monotonicity\<close>

lemma lower_present_free: "xpresent_free \<phi> \<Longrightarrow> present_free (lower \<phi>)"
  by (induction \<phi>) simp_all

text \<open>Theorem T2 of the core for the extended language: a definite value of a condition
  without status atoms, PRESENT and DEFAULT survives every extension of the values, whatever
  happens to the statuses.\<close>

theorem monotone_carries_over:
  "status_free \<phi> \<Longrightarrow> xpresent_free \<phi> \<Longrightarrow> \<sigma> \<sqsubseteq> \<sigma>' \<Longrightarrow> xeval \<phi> (\<sigma>, \<tau>) = Some b
   \<Longrightarrow> xeval \<phi> (\<sigma>', \<tau>') = Some b"
proof -
  assume sf: "status_free \<phi>" and pf: "xpresent_free \<phi>" and le: "\<sigma> \<sqsubseteq> \<sigma>'"
    and val: "xeval \<phi> (\<sigma>, \<tau>) = Some b"
  from val have "eval (lower \<phi>) \<sigma> = Some b"
    by (simp add: status_free_conservative[OF sf])
  from T2_monotone[OF lower_present_free[OF pf] le this]
  show "xeval \<phi> (\<sigma>', \<tau>') = Some b"
    by (simp add: status_free_conservative[OF sf])
qed

text \<open>The total status atom is not monotone in the statuses, like PRESENT in the values (T3):
  on the empty statuses it answers a definite "no", and setting the status overturns it.\<close>

theorem xstatus_total_not_mono:
  "\<exists>(\<sigma> :: (nat, atom) state) (\<tau> :: nat \<rightharpoonup> nat) \<tau>' m k.
   \<tau> \<subseteq>\<^sub>m \<tau>' \<and> xeval (XStatus m k) (\<sigma>, \<tau>) = Some False \<and> xeval (XStatus m k) (\<sigma>, \<tau>') = Some True"
  by (rule exI[of _ Map.empty], rule exI[of _ Map.empty], rule exI[of _ "[0 \<mapsto> 0]"],
      rule exI[of _ 0], rule exI[of _ 0]) simp

lemma xeval_b_mono:
  "xpresent_free \<phi> \<Longrightarrow> \<sigma> \<sqsubseteq> \<sigma>' \<Longrightarrow> \<tau> \<subseteq>\<^sub>m \<tau>' \<Longrightarrow> xeval_b \<phi> (\<sigma>, \<tau>) \<preceq> xeval_b \<phi> (\<sigma>', \<tau>')"
proof (induction \<phi>)
  case (XBase e)
  then show ?case by (simp add: eval_mono)
next
  case (XStatus m k)
  show ?case
  proof (cases "\<tau> m")
    case None
    then show ?thesis by (simp add: approx_def)
  next
    case (Some k')
    with XStatus.prems(3) have "\<tau>' m = Some k'"
      by (metis domI map_le_def)
    with Some show ?thesis by simp
  qed
qed (simp_all add: knot_mono kand_mono kor_mono)

text \<open>The status atom that is undefined while the status is not set is monotone: a definite
  value survives every extension of the values and of the statuses, for every condition
  without PRESENT and DEFAULT, status atoms included.\<close>

theorem xstatus_bot_mono:
  "xpresent_free \<phi> \<Longrightarrow> \<sigma> \<sqsubseteq> \<sigma>' \<Longrightarrow> \<tau> \<subseteq>\<^sub>m \<tau>' \<Longrightarrow> xeval_b \<phi> (\<sigma>, \<tau>) = Some b
   \<Longrightarrow> xeval_b \<phi> (\<sigma>', \<tau>') = Some b"
  using xeval_b_mono[of \<phi> \<sigma> \<sigma>' \<tau> \<tau>'] by (simp add: approx_def)


section \<open>The condition is necessary\<close>

text \<open>The commands RedSetVal and RedSetStat act by their projections exactly when their
  side effects are switched off: f and g give None everywhere. With the theorem
  factorization_iff_no_side_effects this decides the factorization of rexec: it holds for
  every list of commands exactly when there is no side effect at all.\<close>

lemma rstep_projections_iff:
  "(\<forall>c \<xi>. rstep f g c \<xi> = (exec_v (rvpart1 c) (fst \<xi>), exec_s (rspart1 c) (snd \<xi>)))
   \<longleftrightarrow> (\<forall>x v. f x v = None) \<and> (\<forall>m k. g m k = None)"
proof
  assume acts: "\<forall>c \<xi>. rstep f g c \<xi> = (exec_v (rvpart1 c) (fst \<xi>), exec_s (rspart1 c) (snd \<xi>))"
  show "(\<forall>x v. f x v = None) \<and> (\<forall>m k. g m k = None)"
  proof (intro conjI allI)
    fix x v
    show "f x v = None"
    proof (cases "f x v")
      case None
      then show ?thesis .
    next
      case (Some mk)
      obtain m k where mk: "mk = (m, k)" by (cases mk)
      from acts[rule_format, of "RedSetVal x v" "(Map.empty, Map.empty)"] Some mk
      have "[m \<mapsto> k] = Map.empty"
        by (simp add: exec_v_def exec_s_def)
      then show ?thesis by simp
    qed
  next
    fix m k
    show "g m k = None"
    proof (cases "g m k")
      case None
      then show ?thesis .
    next
      case (Some xv)
      obtain x v where xv: "xv = (x, v)" by (cases xv)
      from acts[rule_format, of "RedSetStat m k" "(Map.empty, Map.empty)"] Some xv
      have "[x \<mapsto> v] = Map.empty"
        by (simp add: exec_v_def exec_s_def)
      then show ?thesis by simp
    qed
  qed
next
  assume none: "(\<forall>x v. f x v = None) \<and> (\<forall>m k. g m k = None)"
  show "\<forall>c \<xi>. rstep f g c \<xi> = (exec_v (rvpart1 c) (fst \<xi>), exec_s (rspart1 c) (snd \<xi>))"
  proof (intro allI)
    fix c \<xi>
    show "rstep f g c \<xi> = (exec_v (rvpart1 c) (fst \<xi>), exec_s (rspart1 c) (snd \<xi>))"
      using none by (cases c) (simp_all add: xstep_projections exec_v_def exec_s_def)
  qed
qed

lemma rexec_factorizes_iff:
  "(\<forall>cs \<xi>. rexec f g cs \<xi> = (exec_v (rvpart cs) (fst \<xi>), exec_s (rspart cs) (snd \<xi>)))
   \<longleftrightarrow> (\<forall>x v. f x v = None) \<and> (\<forall>m k. g m k = None)"
  unfolding rexec_def rvpart_def rspart_def
  by (simp only: factorization_iff_no_side_effects rstep_projections_iff)

text \<open>A side effect from the values to the statuses: RedSetVal 0 v is a value command by its
  projections, and its execution also sets the status 0. The execution is not the pair of the
  two projected executions, and a status formula changes although no status command ran.\<close>

theorem side_effect_breaks_factorization:
  "\<exists>f g cs (\<xi> :: (nat, atom, nat, nat) xstate).
   rexec f g cs \<xi> \<noteq> (exec_v (rvpart cs) (fst \<xi>), exec_s (rspart cs) (snd \<xi>))"
  by (rule exI[of _ "\<lambda>x v. Some (0, 0)"], rule exI[of _ "\<lambda>m k. None"],
      rule exI[of _ "[RedSetVal 0 (ABool True)]"], rule exI[of _ "(Map.empty, Map.empty)"])
     (simp add: rexec_def rvpart_def rspart_def exec_v_def exec_s_def)

theorem side_effect_changes_status_formula:
  "\<exists>f g cs (\<xi> :: (nat, atom, nat, nat) xstate) m k.
   rspart cs = [] \<and> xeval (XStatus m k) (rexec f g cs \<xi>) \<noteq> xeval (XStatus m k) \<xi>"
  by (rule exI[of _ "\<lambda>x v. Some (0, 0)"], rule exI[of _ "\<lambda>m k. None"],
      rule exI[of _ "[RedSetVal 0 (ABool True)]"], rule exI[of _ "(Map.empty, Map.empty)"],
      rule exI[of _ 0], rule exI[of _ 0])
     (simp add: rexec_def rspart_def)

text \<open>A side effect from the statuses to the values: RedSetStat 0 0 is a status command by
  its projections, and its execution also sets the value 0. A condition of the core, which has
  no status atom, changes its definite value from false to true.\<close>

theorem side_effect_breaks_status_free:
  "\<exists>f g cs (\<xi> :: (nat, atom, nat, nat) xstate) (\<phi> :: (nat, atom, nat, nat) xexpr).
   status_free \<phi> \<and> rvpart cs = [] \<and> xeval \<phi> (rexec f g cs \<xi>) \<noteq> xeval \<phi> \<xi>"
  by (rule exI[of _ "\<lambda>x v. None"], rule exI[of _ "\<lambda>m k. Some (0, ABool True)"],
      rule exI[of _ "[RedSetStat 0 0]"], rule exI[of _ "([0 \<mapsto> ABool False], Map.empty)"],
      rule exI[of _ "XBase (EEq (VName 0) (VConst (ABool True)))"])
     (simp add: rexec_def rvpart_def)

text \<open>An evaluation with a side effect: SSet 0 0 gives true and sets the status that
  SStatus 0 0 reads, so the value of the conjunction depends on the order of its operands.
  Without side effects the conjunction commutes (T1 of the core).\<close>

theorem side_effect_breaks_commutativity:
  "\<exists>a b (\<xi> :: (nat, atom, nat, nat) xstate). fst (seval (SAnd a b) \<xi>) \<noteq> fst (seval (SAnd b a) \<xi>)"
  by (rule exI[of _ "SSet 0 0"], rule exI[of _ "SStatus 0 0"], rule exI[of _ "(Map.empty, Map.empty)"])
     simp

theorem pure_and_commutes: "xeval (XAnd \<phi> \<psi>) \<xi> = xeval (XAnd \<psi> \<phi>) \<xi>"
  by (simp add: kand_commute)


section \<open>Probes of part A\<close>

text \<open>The premises of the theorems above hold on concrete values, and their conclusions say
  something there.\<close>

lemma status_free_conservative_witness:
  "\<exists>(a :: (nat, atom, nat, nat) xexpr) b \<sigma> \<tau>.
   status_free (XAnd (XNot a) b) \<and> xeval (XAnd (XNot a) b) (\<sigma>, \<tau>) = Some True"
  by (rule exI[of _ "XBase (EEq (VName 0) (VConst (ABool False)))"], rule exI[of _ "XBase ETrue"],
      rule exI[of _ "[0 \<mapsto> ABool True]"], rule exI[of _ Map.empty])
     simp

lemma status_free_ignores_status_cmds_witness:
  "\<exists>(cs :: (nat, atom, nat, nat) cmd list) cs' \<xi>.
   cs \<noteq> cs' \<and> vpart cs = vpart cs' \<and> (\<exists>m k. SC (SetStat m k) \<in> set cs)
   \<and> (\<exists>x v m k. Joint x v m k \<in> set cs) \<and> fst (exec cs \<xi>) \<noteq> fst \<xi>"
  by (rule exI[of _ "[SC (SetStat 0 0), Joint 0 (ABool True) 0 1]"],
      rule exI[of _ "[VC (SetVal 0 (ABool True))]"], rule exI[of _ "(Map.empty, Map.empty)"])
     (simp add: vpart_def exec_def)

lemma value_cmds_keep_status_witness:
  "\<exists>(cs :: (nat, atom, nat, nat) cmd list) \<xi>. cs \<noteq> [] \<and> spart cs = [] \<and> fst (exec cs \<xi>) \<noteq> fst \<xi>"
  by (rule exI[of _ "[VC (SetVal 0 (ABool True))]"], rule exI[of _ "(Map.empty, Map.empty)"])
     (simp add: spart_def exec_def)

lemma monotone_carries_over_witness:
  "\<exists>(a :: (nat, atom, nat, nat) xexpr) c \<sigma> \<sigma>' \<tau> \<tau>' b.
   status_free (XAnd (XNot a) c) \<and> xpresent_free (XAnd (XNot a) c) \<and> \<sigma> \<sqsubseteq> \<sigma>' \<and> \<sigma> \<noteq> \<sigma>' \<and> \<tau> \<noteq> \<tau>'
   \<and> xeval (XAnd (XNot a) c) (\<sigma>, \<tau>) = Some b"
  by (rule exI[of _ "XBase (EEq (VName 0) (VConst (ABool False)))"], rule exI[of _ "XBase ETrue"],
      rule exI[of _ "[0 \<mapsto> ABool True]"], rule exI[of _ "[0 \<mapsto> ABool True, 1 \<mapsto> ABool True]"],
      rule exI[of _ Map.empty], rule exI[of _ "[0 \<mapsto> 0]"], rule exI[of _ True])
     (auto simp: info_le_def dest: fun_cong[of _ _ 1] fun_cong[of _ _ 0])

lemma xstatus_bot_mono_witness:
  "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau> \<tau>' b.
   \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> \<sigma> \<sqsubseteq> \<sigma>' \<and> \<tau> \<subseteq>\<^sub>m \<tau>' \<and> \<tau> \<noteq> \<tau>' \<and> xeval_b \<phi> (\<sigma>, \<tau>) = Some b"
  by (rule exI[of _ "XStatus 0 0"], rule exI[of _ Map.empty], rule exI[of _ "[0 \<mapsto> ABool True]"],
      rule exI[of _ "[0 \<mapsto> 0]"], rule exI[of _ "[0 \<mapsto> 0, 1 \<mapsto> 0]"], rule exI[of _ True])
     (auto simp: info_le_def map_le_def dest: fun_cong[of _ _ 1])

end
