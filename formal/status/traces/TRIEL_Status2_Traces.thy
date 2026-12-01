(*  Title:      TRIEL_Status2_Traces.thy
    Purpose:    Part 2 of the statuses of facts, statuses beside a trace: the theorems on
                verdicts, the monitor and statuses that become known, each with the name and
                the statement that TRIEL_Status2_Statements restates, and their probes.
                The theory defines nothing; every lemma has a proof.
*)

theory TRIEL_Status2_Traces
  imports TRIEL_Status2_Defs TRIEL_Status.TRIEL_Status_Names
begin

section \<open>Part A: statuses beside a trace\<close>

subsection \<open>Conservativity on traces\<close>

text \<open>The second reading agrees with the core on a condition without a status atom, as the
  first does (status_free_conservative of TRIEL_Status_Names).\<close>

lemma status_free_conservative_b: "status_free \<phi> \<Longrightarrow> xeval_b \<phi> (\<sigma>, \<tau>) = eval (lower \<phi>) \<sigma>"
  by (induction \<phi>) simp_all

text \<open>So, for a condition without a status atom, an action is forbidden beside any statuses
  exactly when it is forbidden in the core, under both readings. The two predicates on entries
  are stated as equal functions, so that the equation also rewrites under LEAST.\<close>

lemma xforbidden_status_free:
  "status_free \<phi> \<Longrightarrow> xforbidden xeval s a \<phi> \<pi> T = forbidden s a (lower \<phi>) \<pi>"
  by (rule ext) (simp add: xforbidden_def forbidden_def status_free_conservative)

lemma xforbidden_status_free_b:
  "status_free \<phi> \<Longrightarrow> xforbidden xeval_b s a \<phi> \<pi> T = forbidden s a (lower \<phi>) \<pi>"
  by (rule ext) (simp add: xforbidden_def forbidden_def status_free_conservative_b)

text \<open>The verdict of a prohibition and the decision of the monitor are those of the core.\<close>

theorem xverdict_conservative:
  "status_free \<phi> \<Longrightarrow> xpr_verdict xeval s a \<phi> \<pi> T = pr_verdict s a (lower \<phi>) \<pi>"
  by (simp add: xpr_verdict_def pr_verdict_def xforbidden_status_free)

theorem xverdict_conservative_b:
  "status_free \<phi> \<Longrightarrow> xpr_verdict xeval_b s a \<phi> \<pi> T = pr_verdict s a (lower \<phi>) \<pi>"
  by (simp add: xpr_verdict_def pr_verdict_def xforbidden_status_free_b)

theorem xblocks_conservative:
  "status_free \<phi> \<Longrightarrow> xblocks xeval \<phi> (\<sigma>, \<tau>) = blocks (lower \<phi>) \<sigma>"
  by (simp add: xblocks_def blocks_def status_free_conservative)

theorem xblocks_conservative_b:
  "status_free \<phi> \<Longrightarrow> xblocks xeval_b \<phi> (\<sigma>, \<tau>) = blocks (lower \<phi>) \<sigma>"
  by (simp add: xblocks_def blocks_def status_free_conservative_b)


subsection \<open>Finality\<close>

lemma xforbidden_less: "xforbidden R s a \<phi> \<pi> T j \<Longrightarrow> j < length \<pi>"
  by (simp add: xforbidden_def)

text \<open>For an entry of the trace, to be a forbidden action is the same in the trace and in
  every continuation of it whose statuses keep the statuses of the entries of the trace: the
  condition is read in the entry before the action, which is an entry of the trace.\<close>

lemma xforbidden_append_keeps:
  assumes j: "j < length \<pi>" and keeps: "skeeps T T' (length \<pi>)"
  shows "xforbidden R s a \<phi> (\<pi> @ \<rho>) T' j \<longleftrightarrow> xforbidden R s a \<phi> \<pi> T j"
proof -
  have j1: "j - 1 < length \<pi>" using j by simp
  from keeps j1 have T: "T' (j - 1) = T (j - 1)" by (simp add: skeeps_def)
  from j1 have s: "st (\<pi> @ \<rho>) (j - 1) = st \<pi> (j - 1)" by simp
  from j have e: "(\<pi> @ \<rho>) ! j = \<pi> ! j" by simp
  from j T s e show ?thesis by (simp add: xforbidden_def)
qed

text \<open>A decided verdict is final: it is the verdict of every continuation of the trace, as
  long as the statuses of the entries of the trace are not rewritten. The reader is arbitrary.\<close>

theorem xverdict_final:
  "xpr_verdict R s a \<phi> \<pi> T \<noteq> Pending \<Longrightarrow> skeeps T T' (length \<pi>)
   \<Longrightarrow> xpr_verdict R s a \<phi> (\<pi> @ \<rho>) T' = xpr_verdict R s a \<phi> \<pi> T"
proof -
  assume decided: "xpr_verdict R s a \<phi> \<pi> T \<noteq> Pending" and keeps: "skeeps T T' (length \<pi>)"
  let ?k = "LEAST j. xforbidden R s a \<phi> \<pi> T j"
  from decided obtain j where j: "xforbidden R s a \<phi> \<pi> T j"
    by (auto simp: xpr_verdict_def split: if_splits)
  have fk: "xforbidden R s a \<phi> \<pi> T ?k" using j by (rule LeastI)
  have kl: "?k < length \<pi>" using fk by (rule xforbidden_less)
  have fk': "xforbidden R s a \<phi> (\<pi> @ \<rho>) T' ?k"
    using fk by (simp add: xforbidden_append_keeps[OF kl keeps])
  have least: "(LEAST j. xforbidden R s a \<phi> (\<pi> @ \<rho>) T' j) = ?k"
  proof (rule Least_equality)
    show "xforbidden R s a \<phi> (\<pi> @ \<rho>) T' ?k" by (rule fk')
  next
    fix y assume y: "xforbidden R s a \<phi> (\<pi> @ \<rho>) T' y"
    show "?k \<le> y"
    proof (rule ccontr)
      assume "\<not> ?k \<le> y"
      then have yk: "y < ?k" by simp
      with kl have yl: "y < length \<pi>" by simp
      from y have "xforbidden R s a \<phi> \<pi> T y" by (simp add: xforbidden_append_keeps[OF yl keeps])
      then have "?k \<le> y" by (rule Least_le)
      with yk show False by simp
    qed
  qed
  have ex: "\<exists>j. xforbidden R s a \<phi> \<pi> T j" using j by blast
  have ex': "\<exists>j. xforbidden R s a \<phi> (\<pi> @ \<rho>) T' j" using fk' by blast
  have "xpr_verdict R s a \<phi> (\<pi> @ \<rho>) T' = Breached (time (\<pi> @ \<rho>) ?k)"
    using ex' least by (simp add: xpr_verdict_def)
  also have "\<dots> = Breached (time \<pi> ?k)" using kl by simp
  also have "\<dots> = xpr_verdict R s a \<phi> \<pi> T" using ex by (simp add: xpr_verdict_def)
  finally show "xpr_verdict R s a \<phi> (\<pi> @ \<rho>) T' = xpr_verdict R s a \<phi> \<pi> T" .
qed

text \<open>The premise skeeps cannot be dropped. On the trace of two entries below, the action at
  entry 1 is taken while the status 0 of entry 0 is set to 0, and the prohibition with the
  condition "status 0 is 0" is breached. Rewrite that status to 1: the same statuses are set
  (the domains agree at every entry), the trace is the same, and the verdict is Pending. Under
  the reading xeval_b nothing here is undefined, so the change is not a refinement of an
  unknown status: a set status was replaced by another one.\<close>

theorem rewritten_status_changes_verdict:
  "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr).
   is_trace \<pi> \<and> (\<forall>j. dom (T' j) = dom (T j)) \<and> xpr_verdict xeval_b s a \<phi> \<pi> T \<noteq> Pending
   \<and> xpr_verdict xeval_b s a \<phi> \<pi> T' \<noteq> xpr_verdict xeval_b s a \<phi> \<pi> T"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), (Map.empty, 1, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?T = "(\<lambda>j. [0 \<mapsto> 0]) :: (nat, nat) strace"
  let ?T' = "(\<lambda>j. [0 \<mapsto> 1]) :: (nat, nat) strace"
  let ?\<phi> = "XStatus 0 0 :: (nat, atom, nat, nat) xexpr"
  have tr: "is_trace ?\<pi>" by (simp add: is_trace_def)
  have doms: "\<forall>j. dom (?T' j) = dom (?T j)" by simp
  have "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T 1" by (simp add: xforbidden_def does_def st_def)
  then have decided: "xpr_verdict xeval_b 0 0 ?\<phi> ?\<pi> ?T \<noteq> Pending" by (auto simp: xpr_verdict_def)
  have "\<not> xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T' j" for j by (simp add: xforbidden_def)
  then have "xpr_verdict xeval_b 0 0 ?\<phi> ?\<pi> ?T' = Pending" by (simp add: xpr_verdict_def)
  with decided have changed: "xpr_verdict xeval_b 0 0 ?\<phi> ?\<pi> ?T' \<noteq> xpr_verdict xeval_b 0 0 ?\<phi> ?\<pi> ?T"
    by simp
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?T], rule exI[of _ ?T'], rule exI[of _ 0], rule exI[of _ 0],
        rule exI[of _ ?\<phi>], intro conjI)
       (rule tr doms decided changed)+
qed


subsection \<open>The monitor\<close>

text \<open>A monitor that let through only the actions it does not block leaves no breach, as
  enforced_no_breach of the core. The reader is arbitrary: this holds by the definitions, since
  a forbidden action is one whose condition reads true, and the monitor blocks unless it reads
  false.\<close>

theorem xenforced_no_breach:
  "(\<And>j. 1 \<le> j \<Longrightarrow> j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow> \<not> xblocks R \<phi> (st \<pi> (j - 1), T (j - 1)))
   \<Longrightarrow> xpr_verdict R s a \<phi> \<pi> T = Pending"
proof -
  assume allowed: "\<And>j. 1 \<le> j \<Longrightarrow> j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j))
    \<Longrightarrow> \<not> xblocks R \<phi> (st \<pi> (j - 1), T (j - 1))"
  have "\<not> xforbidden R s a \<phi> \<pi> T j" for j
    using allowed[of j] unfolding xforbidden_def xblocks_def by auto
  then show "xpr_verdict R s a \<phi> \<pi> T = Pending" by (simp add: xpr_verdict_def)
qed


section \<open>Part C: unknown statuses that become known\<close>

text \<open>Under the reading xeval_b an action that the monitor let through stays let through when
  the values and the statuses become more: the condition was known to be false, and a definite
  value survives (xstatus_bot_mono of TRIEL_Status_Names).\<close>

theorem allowed_b_stays_allowed:
  "xpresent_free \<phi> \<Longrightarrow> \<sigma> \<sqsubseteq> \<sigma>' \<Longrightarrow> \<tau> \<subseteq>\<^sub>m \<tau>' \<Longrightarrow> \<not> xblocks xeval_b \<phi> (\<sigma>, \<tau>)
   \<Longrightarrow> \<not> xblocks xeval_b \<phi> (\<sigma>', \<tau>')"
  using xstatus_bot_mono[of \<phi> \<sigma> \<sigma>' \<tau> \<tau>' False] by (simp add: xblocks_def)

text \<open>A forbidden action stays forbidden when the entries carry more data and the statuses of
  the entries are refined.\<close>

theorem xforbidden_b_refine_mono:
  "xpresent_free \<phi> \<Longrightarrow> data_le \<pi> \<pi>' \<Longrightarrow> srefines T T' (length \<pi>)
   \<Longrightarrow> xforbidden xeval_b s a \<phi> \<pi> T j \<Longrightarrow> xforbidden xeval_b s a \<phi> \<pi>' T' j"
proof -
  assume pf: "xpresent_free \<phi>" and le: "data_le \<pi> \<pi>'" and ref: "srefines T T' (length \<pi>)"
    and f: "xforbidden xeval_b s a \<phi> \<pi> T j"
  from f have j: "1 \<le> j" "j < length \<pi>" and d: "does s a (evt (\<pi> ! j))"
    and c: "xeval_b \<phi> (st \<pi> (j - 1), T (j - 1)) = Some True"
    by (simp_all add: xforbidden_def)
  have j1: "j - 1 < length \<pi>" using j(2) by simp
  from ref j1 have T: "T (j - 1) \<subseteq>\<^sub>m T' (j - 1)" by (simp add: srefines_def)
  from xstatus_bot_mono[OF pf data_le_st[OF le j1] T c]
  have c': "xeval_b \<phi> (st \<pi>' (j - 1), T' (j - 1)) = Some True" .
  from data_le_evt[OF le j(2)] d have d': "does s a (evt (\<pi>' ! j))" by simp
  from j c' d' show "xforbidden xeval_b s a \<phi> \<pi>' T' j"
    by (simp add: xforbidden_def data_le_length[OF le])
qed

text \<open>So a breach found with less data and fewer statuses is a breach with more, and its time
  can only move earlier: the first forbidden action is still forbidden, and an earlier action,
  whose condition was undefined, may have become forbidden.\<close>

theorem breach_b_not_later:
  "is_trace \<pi> \<Longrightarrow> xpresent_free \<phi> \<Longrightarrow> data_le \<pi> \<pi>' \<Longrightarrow> srefines T T' (length \<pi>)
   \<Longrightarrow> xpr_verdict xeval_b s a \<phi> \<pi> T = Breached t \<Longrightarrow> \<exists>t'. xpr_verdict xeval_b s a \<phi> \<pi>' T' = Breached t' \<and> t' \<le> t"
proof -
  assume tr: "is_trace \<pi>" and pf: "xpresent_free \<phi>" and le: "data_le \<pi> \<pi>'"
    and ref: "srefines T T' (length \<pi>)" and b: "xpr_verdict xeval_b s a \<phi> \<pi> T = Breached t"
  let ?k = "LEAST j. xforbidden xeval_b s a \<phi> \<pi> T j"
  let ?k' = "LEAST j. xforbidden xeval_b s a \<phi> \<pi>' T' j"
  from b obtain j where j: "xforbidden xeval_b s a \<phi> \<pi> T j"
    by (auto simp: xpr_verdict_def split: if_splits)
  have fk: "xforbidden xeval_b s a \<phi> \<pi> T ?k" using j by (rule LeastI)
  have kl: "?k < length \<pi>" using fk by (rule xforbidden_less)
  have ex: "\<exists>j. xforbidden xeval_b s a \<phi> \<pi> T j" using j by blast
  have teq: "t = time \<pi> ?k" using b ex by (simp add: xpr_verdict_def)
  have fk': "xforbidden xeval_b s a \<phi> \<pi>' T' ?k"
    by (rule xforbidden_b_refine_mono[OF pf le ref fk])
  have k'k: "?k' \<le> ?k" using fk' by (rule Least_le)
  have ex': "\<exists>j. xforbidden xeval_b s a \<phi> \<pi>' T' j" using fk' by blast
  have v': "xpr_verdict xeval_b s a \<phi> \<pi>' T' = Breached (time \<pi>' ?k')"
    using ex' by (simp add: xpr_verdict_def)
  have k'l: "?k' < length \<pi>" using k'k kl by simp
  have "time \<pi>' ?k' = time \<pi> ?k'" by (rule data_le_time[OF le k'l])
  also have "time \<pi> ?k' \<le> time \<pi> ?k" by (rule time_mono[OF tr k'k kl])
  finally have "time \<pi>' ?k' \<le> t" by (simp add: teq)
  with v' show "\<exists>t'. xpr_verdict xeval_b s a \<phi> \<pi>' T' = Breached t' \<and> t' \<le> t" by blast
qed

text \<open>The total reading xeval does not have this property. While the status is not set, the
  atom "status 0 is 0" reads a definite "no", and the monitor lets the action through; once the
  status is set to 0 it reads "yes", and the monitor blocks. The statuses only grew.\<close>

theorem total_atom_allowed_can_flip:
  "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<tau> \<tau>'.
   xpresent_free \<phi> \<and> \<tau> \<subseteq>\<^sub>m \<tau>' \<and> \<not> xblocks xeval \<phi> (\<sigma>, \<tau>) \<and> xblocks xeval \<phi> (\<sigma>, \<tau>')"
  by (rule exI[of _ "XStatus 0 0"], rule exI[of _ Map.empty], rule exI[of _ Map.empty],
      rule exI[of _ "[0 \<mapsto> 0]"])
     (simp add: xblocks_def)

text \<open>The two readings of an atom whose status is not set, and what the monitor does with each:
  under xeval_b the atom is undefined and the monitor blocks (a pause); under xeval the atom is
  a definite "no" and the monitor lets the action through.\<close>

lemma unset_status_undefined_b: "\<tau> m = None \<Longrightarrow> xeval_b (XStatus m k) (\<sigma>, \<tau>) = None"
  by simp

lemma unset_status_blocks_b: "\<tau> m = None \<Longrightarrow> xblocks xeval_b (XStatus m k) (\<sigma>, \<tau>)"
  by (simp add: xblocks_def)

lemma unset_status_no_total: "\<tau> m = None \<Longrightarrow> xeval (XStatus m k) (\<sigma>, \<tau>) = Some False"
  by simp

lemma unset_status_allows_total: "\<tau> m = None \<Longrightarrow> \<not> xblocks xeval (XStatus m k) (\<sigma>, \<tau>)"
  by (simp add: xblocks_def)


section \<open>Probes of parts A and C\<close>

text \<open>The premises of the theorems above hold on concrete values, and their conclusions say
  something there.\<close>

lemma differs_at: "f x \<noteq> g x \<Longrightarrow> f \<noteq> g"
  by auto

lemma xverdict_conservative_witness:
  "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) (\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) s a \<sigma>.
   is_trace \<pi> \<and> status_free \<phi> \<and> T 0 \<noteq> Map.empty \<and> xpr_verdict xeval s a \<phi> \<pi> T \<noteq> Pending
   \<and> eval (lower \<phi>) \<sigma> = Some False"
proof -
  let ?\<phi> = "XBase (EEq (VName 0) (VConst (ABool True))) :: (nat, atom, nat, nat) xexpr"
  let ?\<pi> = "[([0 \<mapsto> ABool True], 0, Tick), (Map.empty, 1, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?T = "(\<lambda>j. [0 \<mapsto> 0]) :: (nat, nat) strace"
  have tr: "is_trace ?\<pi>" by (simp add: is_trace_def)
  have sf: "status_free ?\<phi>" by simp
  have ne: "?T 0 \<noteq> Map.empty" by simp
  have "xforbidden xeval 0 0 ?\<phi> ?\<pi> ?T 1" by (simp add: xforbidden_def does_def st_def)
  then have decided: "xpr_verdict xeval 0 0 ?\<phi> ?\<pi> ?T \<noteq> Pending" by (auto simp: xpr_verdict_def)
  have ev: "eval (lower ?\<phi>) [0 \<mapsto> ABool False] = Some False" by simp
  show ?thesis
    by (rule exI[of _ ?\<phi>], rule exI[of _ ?\<pi>], rule exI[of _ ?T], rule exI[of _ 0], rule exI[of _ 0],
        rule exI[of _ "[0 \<mapsto> ABool False]"], intro conjI)
       (rule tr sf ne decided ev)+
qed

lemma xverdict_conservative_b_witness:
  "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) (\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) s a \<sigma>.
   is_trace \<pi> \<and> status_free \<phi> \<and> T 0 \<noteq> Map.empty \<and> xpr_verdict xeval_b s a \<phi> \<pi> T \<noteq> Pending
   \<and> eval (lower \<phi>) \<sigma> = Some False"
proof -
  let ?\<phi> = "XBase (EEq (VName 0) (VConst (ABool True))) :: (nat, atom, nat, nat) xexpr"
  let ?\<pi> = "[([0 \<mapsto> ABool True], 0, Tick), (Map.empty, 1, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?T = "(\<lambda>j. [0 \<mapsto> 0]) :: (nat, nat) strace"
  have tr: "is_trace ?\<pi>" by (simp add: is_trace_def)
  have sf: "status_free ?\<phi>" by simp
  have ne: "?T 0 \<noteq> Map.empty" by simp
  have "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T 1" by (simp add: xforbidden_def does_def st_def)
  then have decided: "xpr_verdict xeval_b 0 0 ?\<phi> ?\<pi> ?T \<noteq> Pending" by (auto simp: xpr_verdict_def)
  have ev: "eval (lower ?\<phi>) [0 \<mapsto> ABool False] = Some False" by simp
  show ?thesis
    by (rule exI[of _ ?\<phi>], rule exI[of _ ?\<pi>], rule exI[of _ ?T], rule exI[of _ 0], rule exI[of _ 0],
        rule exI[of _ "[0 \<mapsto> ABool False]"], intro conjI)
       (rule tr sf ne decided ev)+
qed

lemma xblocks_conservative_witness:
  "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau>.
   status_free \<phi> \<and> \<tau> \<noteq> Map.empty \<and> xblocks xeval \<phi> (\<sigma>, \<tau>) \<and> \<not> xblocks xeval \<phi> (\<sigma>', \<tau>)"
  by (rule exI[of _ "XBase (EEq (VName 0) (VConst (ABool True)))"], rule exI[of _ "[0 \<mapsto> ABool True]"],
      rule exI[of _ "[0 \<mapsto> ABool False]"], rule exI[of _ "[0 \<mapsto> 0]"])
     (simp add: xblocks_def)

lemma xblocks_conservative_b_witness:
  "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau>.
   status_free \<phi> \<and> \<tau> \<noteq> Map.empty \<and> \<not> xblocks xeval_b \<phi> (\<sigma>, \<tau>) \<and> xblocks xeval_b \<phi> (\<sigma>', \<tau>)"
  by (rule exI[of _ "XBase (EEq (VName 0) (VConst (ABool True)))"], rule exI[of _ "[0 \<mapsto> ABool False]"],
      rule exI[of _ "[0 \<mapsto> ABool True]"], rule exI[of _ "[0 \<mapsto> 0]"])
     (simp add: xblocks_def)

text \<open>Finality: the trace of two entries is breached at entry 1 and is continued by two more
  entries. The statuses of the two entries are kept; the status of entry 3 is another one; and
  entry 3 is a second forbidden action. The verdict is still the breach at entry 1.\<close>

lemma xverdict_final_witness:
  "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) \<rho> (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr).
   is_trace (\<pi> @ \<rho>) \<and> \<not> status_free \<phi> \<and> skeeps T T' (length \<pi>) \<and> xpr_verdict xeval s a \<phi> \<pi> T \<noteq> Pending
   \<and> (\<exists>j. length \<pi> \<le> j \<and> j < length (\<pi> @ \<rho>) \<and> T' j \<noteq> T j)
   \<and> (\<exists>k. length \<pi> \<le> k \<and> xforbidden xeval s a \<phi> (\<pi> @ \<rho>) T' k)"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), (Map.empty, 1, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?\<rho> = "[(Map.empty, 2, Tick), (Map.empty, 3, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?T = "(\<lambda>j. [0 \<mapsto> 0]) :: (nat, nat) strace"
  let ?T' = "(\<lambda>j. if j = 3 then Map.empty else [0 \<mapsto> 0]) :: (nat, nat) strace"
  let ?\<phi> = "XStatus 0 0 :: (nat, atom, nat, nat) xexpr"
  have tr: "is_trace (?\<pi> @ ?\<rho>)" by (simp add: is_trace_def)
  have nsf: "\<not> status_free ?\<phi>" by simp
  have keeps: "skeeps ?T ?T' (length ?\<pi>)" by (auto simp: skeeps_def)
  have "xforbidden xeval 0 0 ?\<phi> ?\<pi> ?T 1" by (simp add: xforbidden_def does_def st_def)
  then have decided: "xpr_verdict xeval 0 0 ?\<phi> ?\<pi> ?T \<noteq> Pending" by (auto simp: xpr_verdict_def)
  have ne3: "?T' 3 \<noteq> ?T 3" by (rule differs_at[where x = 0]) simp
  have differs: "\<exists>j. length ?\<pi> \<le> j \<and> j < length (?\<pi> @ ?\<rho>) \<and> ?T' j \<noteq> ?T j"
    using ne3 by (intro exI[of _ 3]) simp
  have later: "\<exists>k. length ?\<pi> \<le> k \<and> xforbidden xeval 0 0 ?\<phi> (?\<pi> @ ?\<rho>) ?T' k"
    by (rule exI[of _ 3]) (simp add: xforbidden_def does_def st_def)
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?\<rho>], rule exI[of _ ?T], rule exI[of _ ?T'], rule exI[of _ 0],
        rule exI[of _ 0], rule exI[of _ ?\<phi>], intro conjI)
       (rule tr nsf keeps decided differs later)+
qed

text \<open>The monitor: the status is not set, the total atom reads "no", the monitor does not
  block the one action of the trace, and the premise of xenforced_no_breach holds with an
  action in the trace.\<close>

lemma xenforced_no_breach_witness:
  "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) s a (\<phi> :: (nat, atom, nat, nat) xexpr).
   is_trace \<pi> \<and> \<not> status_free \<phi> \<and> (\<exists>j. 1 \<le> j \<and> j < length \<pi> \<and> does s a (evt (\<pi> ! j)))
   \<and> (\<forall>j. 1 \<le> j \<longrightarrow> j < length \<pi> \<longrightarrow> does s a (evt (\<pi> ! j)) \<longrightarrow> \<not> xblocks xeval \<phi> (st \<pi> (j - 1), T (j - 1)))"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), (Map.empty, 1, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?T = "(\<lambda>j. Map.empty) :: (nat, nat) strace"
  let ?\<phi> = "XStatus 0 0 :: (nat, atom, nat, nat) xexpr"
  have tr: "is_trace ?\<pi>" by (simp add: is_trace_def)
  have nsf: "\<not> status_free ?\<phi>" by simp
  have act: "\<exists>j. 1 \<le> j \<and> j < length ?\<pi> \<and> does 0 0 (evt (?\<pi> ! j))"
    by (rule exI[of _ 1]) (simp add: does_def)
  have allowed: "\<forall>j. 1 \<le> j \<longrightarrow> j < length ?\<pi> \<longrightarrow> does 0 0 (evt (?\<pi> ! j))
      \<longrightarrow> \<not> xblocks xeval ?\<phi> (st ?\<pi> (j - 1), ?T (j - 1))"
    by (simp add: xblocks_def)
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?T], rule exI[of _ 0], rule exI[of _ 0], rule exI[of _ ?\<phi>],
        intro conjI)
       (rule tr nsf act allowed)+
qed

lemma allowed_b_stays_allowed_witness:
  "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau> \<tau>'.
   \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> \<sigma> \<sqsubseteq> \<sigma>' \<and> \<tau> \<subseteq>\<^sub>m \<tau>' \<and> \<tau> \<noteq> \<tau>' \<and> \<not> xblocks xeval_b \<phi> (\<sigma>, \<tau>)"
proof -
  let ?\<phi> = "XStatus 0 0 :: (nat, atom, nat, nat) xexpr"
  let ?\<sigma> = "Map.empty :: (nat, atom) state"
  let ?\<sigma>' = "[0 \<mapsto> ABool True] :: (nat, atom) state"
  let ?\<tau> = "[0 \<mapsto> 1] :: nat \<rightharpoonup> nat"
  let ?\<tau>' = "[0 \<mapsto> 1, 1 \<mapsto> 0] :: nat \<rightharpoonup> nat"
  have nsf: "\<not> status_free ?\<phi>" by simp
  have pf: "xpresent_free ?\<phi>" by simp
  have le: "?\<sigma> \<sqsubseteq> ?\<sigma>'" by (simp add: info_le_def)
  have sub: "?\<tau> \<subseteq>\<^sub>m ?\<tau>'" by (simp add: map_le_def)
  have ne: "?\<tau> \<noteq> ?\<tau>'" by (rule differs_at[where x = 1]) simp
  have allowed: "\<not> xblocks xeval_b ?\<phi> (?\<sigma>, ?\<tau>)" by (simp add: xblocks_def)
  show ?thesis
    by (rule exI[of _ ?\<phi>], rule exI[of _ ?\<sigma>], rule exI[of _ ?\<sigma>'], rule exI[of _ ?\<tau>], rule exI[of _ ?\<tau>'],
        intro conjI)
       (rule nsf pf le sub ne allowed)+
qed

lemma xforbidden_b_refine_mono_witness:
  "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) \<pi>' (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr) j.
   \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> data_le \<pi> \<pi>' \<and> srefines T T' (length \<pi>) \<and> j < length \<pi>
   \<and> T' (j - 1) \<noteq> T (j - 1) \<and> xforbidden xeval_b s a \<phi> \<pi> T j"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), (Map.empty, 1, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?T = "(\<lambda>j. [0 \<mapsto> 0]) :: (nat, nat) strace"
  let ?T' = "(\<lambda>j. [0 \<mapsto> 0, 1 \<mapsto> 0]) :: (nat, nat) strace"
  let ?\<phi> = "XStatus 0 0 :: (nat, atom, nat, nat) xexpr"
  have nsf: "\<not> status_free ?\<phi>" by simp
  have pf: "xpresent_free ?\<phi>" by simp
  have le: "data_le ?\<pi> ?\<pi>" by (rule data_le_refl)
  have ref: "srefines ?T ?T' (length ?\<pi>)" by (simp add: srefines_def map_le_def)
  have jl: "1 < length ?\<pi>" by simp
  have ne: "?T' (1 - 1) \<noteq> ?T (1 - 1)" by (rule differs_at[where x = 1]) simp
  have f: "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T 1" by (simp add: xforbidden_def does_def st_def)
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?\<pi>], rule exI[of _ ?T], rule exI[of _ ?T'], rule exI[of _ 0],
        rule exI[of _ 0], rule exI[of _ ?\<phi>], rule exI[of _ 1], intro conjI)
       (rule nsf pf le ref jl ne f)+
qed

text \<open>The breach moves earlier. The trace has two actions, at times 1 and 3. With the status
  of entry 0 not set, the condition of the first action is undefined and the breach is the
  second action, at 3; with that status set, the breach is the first action, at 1.\<close>

lemma breach_b_not_later_witness:
  "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) \<pi>' (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr) t t'.
   is_trace \<pi> \<and> \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> data_le \<pi> \<pi>' \<and> srefines T T' (length \<pi>)
   \<and> xpr_verdict xeval_b s a \<phi> \<pi> T = Breached t \<and> xpr_verdict xeval_b s a \<phi> \<pi>' T' = Breached t' \<and> t' < t"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), (Map.empty, 1, Deontic 0 0 MustNot), (Map.empty, 2, Tick),
              (Map.empty, 3, Deontic 0 0 MustNot)] :: (nat, atom, nat, nat) itrace"
  let ?T = "(\<lambda>j. if j = 0 then Map.empty else [0 \<mapsto> 0]) :: (nat, nat) strace"
  let ?T' = "(\<lambda>j. [0 \<mapsto> 0]) :: (nat, nat) strace"
  let ?\<phi> = "XStatus 0 0 :: (nat, atom, nat, nat) xexpr"
  have tr: "is_trace ?\<pi>" by (simp add: is_trace_def)
  have nsf: "\<not> status_free ?\<phi>" by simp
  have pf: "xpresent_free ?\<phi>" by simp
  have le: "data_le ?\<pi> ?\<pi>" by (rule data_le_refl)
  have ref: "srefines ?T ?T' (length ?\<pi>)" by (simp add: srefines_def)
  have f3: "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T 3" by (simp add: xforbidden_def does_def st_def)
  have nf: "\<not> xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T j" if "j < 3" for j
  proof -
    from that have "j = 0 \<or> j = 1 \<or> j = 2" by arith
    then show ?thesis by (auto simp: xforbidden_def does_def st_def)
  qed
  have least: "(LEAST j. xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T j) = 3"
  proof (rule Least_equality)
    show "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T 3" by (rule f3)
  next
    fix y assume "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T y"
    with nf[of y] show "3 \<le> y" by (cases "y < 3") simp_all
  qed
  have ex: "\<exists>j. xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T j" using f3 by blast
  have v: "xpr_verdict xeval_b 0 0 ?\<phi> ?\<pi> ?T = Breached 3"
    using ex least by (simp add: xpr_verdict_def time_def)
  have f1: "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T' 1" by (simp add: xforbidden_def does_def st_def)
  have least': "(LEAST j. xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T' j) = 1"
  proof (rule Least_equality)
    show "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T' 1" by (rule f1)
  next
    fix y assume "xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T' y"
    then show "1 \<le> y" by (simp add: xforbidden_def)
  qed
  have ex': "\<exists>j. xforbidden xeval_b 0 0 ?\<phi> ?\<pi> ?T' j" using f1 by blast
  have v': "xpr_verdict xeval_b 0 0 ?\<phi> ?\<pi> ?T' = Breached 1"
    using ex' least' by (simp add: xpr_verdict_def time_def)
  have lt: "(1 :: int) < 3" by simp
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?\<pi>], rule exI[of _ ?T], rule exI[of _ ?T'], rule exI[of _ 0],
        rule exI[of _ 0], rule exI[of _ ?\<phi>], rule exI[of _ 3], rule exI[of _ 1], intro conjI)
       (rule tr nsf pf le ref v v' lt)+
qed

end
