(*  Title:      TRIEL_Status2_Statements.thy
    Purpose:    The statements of the theorems of part 2 of the statuses of facts, as
                formal/status/README.md lists them, and of their probes. Each lemma below is
                proved only by the theorem of TRIEL_Status2_Traces or TRIEL_Status2_Arrival
                with the given name (method fact). A theorem that is weaker than the
                statement (another premise, a narrower type, another constant) makes this
                theory fail. Written by the maintainers; its SHA-256 is checked in
                .github/workflows/status.yml.
*)

theory TRIEL_Status2_Statements
  imports TRIEL_Status2_Defs TRIEL_Status2_Traces TRIEL_Status2_Arrival
begin

section \<open>Pins: the names below mean the constants of the definitions and of the core\<close>

lemma "xforbidden = TRIEL_Status2_Defs.xforbidden" by (fact refl)
lemma "xpr_verdict = TRIEL_Status2_Defs.xpr_verdict" by (fact refl)
lemma "xblocks = TRIEL_Status2_Defs.xblocks" by (fact refl)
lemma "skeeps = TRIEL_Status2_Defs.skeeps" by (fact refl)
lemma "srefines = TRIEL_Status2_Defs.srefines" by (fact refl)
lemma "reads_last_sample = TRIEL_Status2_Defs.reads_last_sample" by (fact refl)
lemma "sample_at = TRIEL_Status2_Defs.sample_at" by (fact refl)
lemma "xeval = TRIEL_Status_Defs.xeval" by (fact refl)
lemma "xeval_b = TRIEL_Status_Defs.xeval_b" by (fact refl)
lemma "status_free = TRIEL_Status_Defs.status_free" by (fact refl)
lemma "xpresent_free = TRIEL_Status_Defs.xpresent_free" by (fact refl)
lemma "lower = TRIEL_Status_Defs.lower" by (fact refl)
lemma "pr_verdict = TRIEL_Breach.pr_verdict" by (fact refl)
lemma "blocks = TRIEL_Breach.blocks" by (fact refl)
lemma "blockp = TRIEL_Exec.blockp" by (fact refl)
lemma "data_le = TRIEL_Trace.data_le" by (fact refl)
lemma "does = TRIEL_Trace.does" by (fact refl)
lemma "time = TRIEL_Breach.time" by (fact refl)
lemma "evt = TRIEL_Trace.evt" by (fact refl)
lemma "st = TRIEL_Trace.st" by (fact refl)
lemma "is_trace = TRIEL_Trace.is_trace" by (fact refl)
lemma "(\<sqsubseteq>) = TRIEL_Core.info_le" by (fact refl)


section \<open>Part A: conservativity and finality on traces\<close>

lemma "status_free \<phi> \<Longrightarrow> xpr_verdict xeval s a \<phi> \<pi> T = pr_verdict s a (lower \<phi>) \<pi>"
  by (fact xverdict_conservative)

lemma "status_free \<phi> \<Longrightarrow> xpr_verdict xeval_b s a \<phi> \<pi> T = pr_verdict s a (lower \<phi>) \<pi>"
  by (fact xverdict_conservative_b)

lemma "status_free \<phi> \<Longrightarrow> xblocks xeval \<phi> (\<sigma>, \<tau>) = blocks (lower \<phi>) \<sigma>"
  by (fact xblocks_conservative)

lemma "status_free \<phi> \<Longrightarrow> xblocks xeval_b \<phi> (\<sigma>, \<tau>) = blocks (lower \<phi>) \<sigma>"
  by (fact xblocks_conservative_b)

lemma "xpr_verdict R s a \<phi> \<pi> T \<noteq> Pending \<Longrightarrow> skeeps T T' (length \<pi>)
   \<Longrightarrow> xpr_verdict R s a \<phi> (\<pi> @ \<rho>) T' = xpr_verdict R s a \<phi> \<pi> T"
  by (fact xverdict_final)

lemma "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr).
   is_trace \<pi> \<and> (\<forall>j. dom (T' j) = dom (T j)) \<and> xpr_verdict xeval_b s a \<phi> \<pi> T \<noteq> Pending
   \<and> xpr_verdict xeval_b s a \<phi> \<pi> T' \<noteq> xpr_verdict xeval_b s a \<phi> \<pi> T"
  by (fact rewritten_status_changes_verdict)

lemma "(\<And>j. 1 \<le> j \<Longrightarrow> j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow> \<not> xblocks R \<phi> (st \<pi> (j - 1), T (j - 1)))
   \<Longrightarrow> xpr_verdict R s a \<phi> \<pi> T = Pending"
  by (fact xenforced_no_breach)


section \<open>Part C: unknown statuses that become known\<close>

lemma "xpresent_free \<phi> \<Longrightarrow> \<sigma> \<sqsubseteq> \<sigma>' \<Longrightarrow> \<tau> \<subseteq>\<^sub>m \<tau>' \<Longrightarrow> \<not> xblocks xeval_b \<phi> (\<sigma>, \<tau>)
   \<Longrightarrow> \<not> xblocks xeval_b \<phi> (\<sigma>', \<tau>')"
  by (fact allowed_b_stays_allowed)

lemma "xpresent_free \<phi> \<Longrightarrow> data_le \<pi> \<pi>' \<Longrightarrow> srefines T T' (length \<pi>)
   \<Longrightarrow> xforbidden xeval_b s a \<phi> \<pi> T j \<Longrightarrow> xforbidden xeval_b s a \<phi> \<pi>' T' j"
  by (fact xforbidden_b_refine_mono)

lemma "is_trace \<pi> \<Longrightarrow> xpresent_free \<phi> \<Longrightarrow> data_le \<pi> \<pi>' \<Longrightarrow> srefines T T' (length \<pi>)
   \<Longrightarrow> xpr_verdict xeval_b s a \<phi> \<pi> T = Breached t \<Longrightarrow> \<exists>t'. xpr_verdict xeval_b s a \<phi> \<pi>' T' = Breached t' \<and> t' \<le> t"
  by (fact breach_b_not_later)

lemma "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<tau> \<tau>'.
   xpresent_free \<phi> \<and> \<tau> \<subseteq>\<^sub>m \<tau>' \<and> \<not> xblocks xeval \<phi> (\<sigma>, \<tau>) \<and> xblocks xeval \<phi> (\<sigma>, \<tau>')"
  by (fact total_atom_allowed_can_flip)


section \<open>Part B: the value that a decision reads is a sample\<close>

lemma "is_trace \<pi> \<Longrightarrow> j < length \<pi> \<Longrightarrow> reads_last_sample M \<pi> j \<Longrightarrow> M f = Some m
   \<Longrightarrow> blockp M \<pi> j (f # q) = Some v \<Longrightarrow> \<exists>i \<le> j. sample_at \<pi> f q i v \<and> time \<pi> j - time \<pi> i \<le> m"
  by (fact blockp_reads_a_sample)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M j f q v m.
   is_trace \<pi> \<and> j < length \<pi> \<and> M f = Some m \<and> blockp M \<pi> j (f # q) = Some v \<and> \<not> (\<exists>i \<le> j. sample_at \<pi> f q i v)
   \<and> (\<exists>k \<le> j. 0 < k \<and> evt (\<pi> ! k) \<noteq> Arrival [f] \<and> st \<pi> k (f # q) \<noteq> st \<pi> (k - 1) (f # q))"
  by (fact value_without_arrival_not_a_sample)

lemma "j < length \<pi> \<Longrightarrow> reads_last_sample M (\<pi> @ \<rho>) j \<Longrightarrow> reads_last_sample M \<pi> j"
  by (fact reads_last_sample_prefix)


section \<open>Probes: the premises can be met and the conclusions say something\<close>

lemma "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) (\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) s a \<sigma>.
   is_trace \<pi> \<and> status_free \<phi> \<and> T 0 \<noteq> Map.empty \<and> xpr_verdict xeval s a \<phi> \<pi> T \<noteq> Pending
   \<and> eval (lower \<phi>) \<sigma> = Some False"
  by (fact xverdict_conservative_witness)

lemma "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) (\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) s a \<sigma>.
   is_trace \<pi> \<and> status_free \<phi> \<and> T 0 \<noteq> Map.empty \<and> xpr_verdict xeval_b s a \<phi> \<pi> T \<noteq> Pending
   \<and> eval (lower \<phi>) \<sigma> = Some False"
  by (fact xverdict_conservative_b_witness)

lemma "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau>.
   status_free \<phi> \<and> \<tau> \<noteq> Map.empty \<and> xblocks xeval \<phi> (\<sigma>, \<tau>) \<and> \<not> xblocks xeval \<phi> (\<sigma>', \<tau>)"
  by (fact xblocks_conservative_witness)

lemma "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau>.
   status_free \<phi> \<and> \<tau> \<noteq> Map.empty \<and> \<not> xblocks xeval_b \<phi> (\<sigma>, \<tau>) \<and> xblocks xeval_b \<phi> (\<sigma>', \<tau>)"
  by (fact xblocks_conservative_b_witness)

lemma "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) \<rho> (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr).
   is_trace (\<pi> @ \<rho>) \<and> \<not> status_free \<phi> \<and> skeeps T T' (length \<pi>) \<and> xpr_verdict xeval s a \<phi> \<pi> T \<noteq> Pending
   \<and> (\<exists>j. length \<pi> \<le> j \<and> j < length (\<pi> @ \<rho>) \<and> T' j \<noteq> T j)
   \<and> (\<exists>k. length \<pi> \<le> k \<and> xforbidden xeval s a \<phi> (\<pi> @ \<rho>) T' k)"
  by (fact xverdict_final_witness)

lemma "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) (T :: (nat, nat) strace) s a (\<phi> :: (nat, atom, nat, nat) xexpr).
   is_trace \<pi> \<and> \<not> status_free \<phi> \<and> (\<exists>j. 1 \<le> j \<and> j < length \<pi> \<and> does s a (evt (\<pi> ! j)))
   \<and> (\<forall>j. 1 \<le> j \<longrightarrow> j < length \<pi> \<longrightarrow> does s a (evt (\<pi> ! j)) \<longrightarrow> \<not> xblocks xeval \<phi> (st \<pi> (j - 1), T (j - 1)))"
  by (fact xenforced_no_breach_witness)

lemma "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau> \<tau>'.
   \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> \<sigma> \<sqsubseteq> \<sigma>' \<and> \<tau> \<subseteq>\<^sub>m \<tau>' \<and> \<tau> \<noteq> \<tau>' \<and> \<not> xblocks xeval_b \<phi> (\<sigma>, \<tau>)"
  by (fact allowed_b_stays_allowed_witness)

lemma "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) \<pi>' (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr) j.
   \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> data_le \<pi> \<pi>' \<and> srefines T T' (length \<pi>) \<and> j < length \<pi>
   \<and> T' (j - 1) \<noteq> T (j - 1) \<and> xforbidden xeval_b s a \<phi> \<pi> T j"
  by (fact xforbidden_b_refine_mono_witness)

lemma "\<exists>(\<pi> :: (nat, atom, nat, nat) itrace) \<pi>' (T :: (nat, nat) strace) T' s a (\<phi> :: (nat, atom, nat, nat) xexpr) t t'.
   is_trace \<pi> \<and> \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> data_le \<pi> \<pi>' \<and> srefines T T' (length \<pi>)
   \<and> xpr_verdict xeval_b s a \<phi> \<pi> T = Breached t \<and> xpr_verdict xeval_b s a \<phi> \<pi>' T' = Breached t' \<and> t' < t"
  by (fact breach_b_not_later_witness)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M j f q v m i v' h.
   is_trace \<pi> \<and> j < length \<pi> \<and> reads_last_sample M \<pi> j \<and> M f = Some m \<and> evt (\<pi> ! j) \<noteq> Arrival [f]
   \<and> i < j \<and> sample_at \<pi> f q i v' \<and> v' \<noteq> v \<and> blockp M \<pi> j (f # q) = Some v
   \<and> 0 < h \<and> h < j \<and> evt (\<pi> ! h) \<noteq> Arrival [f] \<and> st \<pi> h (f # q) \<noteq> st \<pi> (h - 1) (f # q)"
  by (fact blockp_reads_a_sample_witness)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) \<rho> M j f m v.
   M f = Some m \<and> \<rho> \<noteq> [] \<and> j < length \<pi> \<and> st \<pi> j [f] = Some v \<and> reads_last_sample M (\<pi> @ \<rho>) j"
  by (fact reads_last_sample_prefix_witness)

end
