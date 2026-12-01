(*  Title:      TRIEL_Status_Fresh.thy
    Purpose:    Part 1 of the statuses of facts, freshness: the one status that the core of
                TRIEL has, the freshness of a factor under MAX_AGE and ON_STALE BLOCK, read
                as a status kept beside the value. The theorems have the names and the
                statements that TRIEL_Status_Statements restates; their probes follow them.
                The theory defines nothing; every lemma has a proof. It uses no theorem of
                TRIEL_Status_Names, so it does not import it.
*)

theory TRIEL_Status_Fresh
  imports TRIEL_Status_Defs
begin

section \<open>ON_STALE BLOCK is a reading through the status\<close>

text \<open>The blocked state of the core is the state of the entry read through the status of
  freshness of each factor, and nothing more: read_through uses neither the trace nor M.\<close>

theorem blockp_is_read_through: "blockp M \<pi> j = read_through (st \<pi> j) (fstat M \<pi> j)"
proof (rule ext)
  fix p
  show "blockp M \<pi> j p = read_through (st \<pi> j) (fstat M \<pi> j) p"
    by (cases p) (simp_all add: blockp_def read_through_def fstat_def split: option.splits)
qed

text \<open>The reading depends on the status: with the same values, a comparison is true under a
  fresh status and undefined under a stale one. So the value and the status are not
  independent when they are read. This is the stated rule of reading, not a side effect of an
  assignment.\<close>

theorem read_through_depends_on_status:
  "\<exists>(\<sigma> :: (nat list, atom) state) \<tau>\<^sub>1 \<tau>\<^sub>2 e. eval e (read_through \<sigma> \<tau>\<^sub>1) \<noteq> eval e (read_through \<sigma> \<tau>\<^sub>2)"
  by (rule exI[of _ "[[0] \<mapsto> ABool True]"], rule exI[of _ "\<lambda>f. Some Fresh"],
      rule exI[of _ "\<lambda>f. Some Stale"], rule exI[of _ "EEq (VName [0]) (VConst (ABool True))"])
     (simp add: read_through_def)


section \<open>The status reads times and events only\<close>

lemma fresh_times_events:
  "(\<And>i. i \<le> j \<Longrightarrow> evt (\<pi> ! i) = evt (\<pi>' ! i) \<and> time \<pi> i = time \<pi>' i)
   \<Longrightarrow> fresh m x \<pi> j \<longleftrightarrow> fresh m x \<pi>' j"
  by (simp add: fresh_def cong: conj_cong)

text \<open>Two traces with the same events and times up to an entry give every factor the same
  status there, whatever their data are: a change of a value does not change a status.\<close>

theorem fstat_reads_only_times_events:
  "(\<And>i. i \<le> j \<Longrightarrow> evt (\<pi> ! i) = evt (\<pi>' ! i) \<and> time \<pi> i = time \<pi>' i)
   \<Longrightarrow> fstat M \<pi> j = fstat M \<pi>' j"
proof -
  assume same: "\<And>i. i \<le> j \<Longrightarrow> evt (\<pi> ! i) = evt (\<pi>' ! i) \<and> time \<pi> i = time \<pi>' i"
  show "fstat M \<pi> j = fstat M \<pi>' j"
    by (rule ext) (simp add: fstat_def fresh_times_events[OF same] split: option.splits)
qed


section \<open>The arrival is the command of the status\<close>

text \<open>Freshness entry by entry: at entry 0 a factor is fresh exactly when it arrives there;
  at a later entry, when it arrives there or an earlier arrival is still within the age.\<close>

lemma fresh_0: "fresh m x \<pi> 0 \<longleftrightarrow> evt (\<pi> ! 0) = Arrival x \<and> 0 \<le> m"
  by (simp add: fresh_def)

lemma fresh_Suc:
  "fresh m x \<pi> (Suc j) \<longleftrightarrow>
     evt (\<pi> ! Suc j) = Arrival x \<and> 0 \<le> m
     \<or> (\<exists>i \<le> j. evt (\<pi> ! i) = Arrival x \<and> time \<pi> (Suc j) - time \<pi> i \<le> m)"
  by (auto simp: fresh_def le_Suc_eq)

theorem arrival_sets_fresh:
  "evt (\<pi> ! j) = Arrival [f] \<Longrightarrow> M f = Some m \<Longrightarrow> 0 \<le> m \<Longrightarrow> fstat M \<pi> j f = Some Fresh"
proof -
  assume arr: "evt (\<pi> ! j) = Arrival [f]" and M: "M f = Some m" and m: "0 \<le> m"
  from arr m have "fresh m [f] \<pi> j"
    unfolding fresh_def by (intro exI[of _ j]) simp
  with M show "fstat M \<pi> j f = Some Fresh"
    by (simp add: fstat_def)
qed

theorem arrival_changes_stale_to_fresh:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f.
   is_trace \<pi> \<and> 1 < length \<pi> \<and> fstat M \<pi> 0 f = Some Stale \<and> evt (\<pi> ! 1) = Arrival [f] \<and> fstat M \<pi> 1 f = Some Fresh"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), (Map.empty, 1, Arrival [0])] :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (0 :: int)"
  have "fstat ?M ?\<pi> 1 0 = Some Fresh"
    by (rule arrival_sets_fresh[where m = 0]) simp_all
  then have "is_trace ?\<pi> \<and> 1 < length ?\<pi> \<and> fstat ?M ?\<pi> 0 0 = Some Stale \<and> evt (?\<pi> ! 1) = Arrival [0]
      \<and> fstat ?M ?\<pi> 1 0 = Some Fresh"
    by (simp add: is_trace_def fstat_def fresh_def)
  then show ?thesis by (intro exI)
qed

text \<open>An arrival need not change the value. Here the factor has the same value in both
  entries; the arrival changes its status only, and with the status what is read.\<close>

lemma arrival_changes_status_only:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f.
   is_trace \<pi> \<and> 1 < length \<pi> \<and> evt (\<pi> ! 1) = Arrival [f] \<and> st \<pi> 1 = st \<pi> 0 \<and> st \<pi> 0 [f] \<noteq> None
   \<and> fstat M \<pi> 0 f = Some Stale \<and> fstat M \<pi> 1 f = Some Fresh
   \<and> blockp M \<pi> 0 [f] = None \<and> blockp M \<pi> 1 [f] = st \<pi> 1 [f]"
proof -
  let ?\<pi> = "[([[0] \<mapsto> ABool True], 0, Tick), ([[0] \<mapsto> ABool True], 1, Arrival [0])]
    :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (0 :: int)"
  have "is_trace ?\<pi> \<and> 1 < length ?\<pi> \<and> evt (?\<pi> ! 1) = Arrival [0] \<and> st ?\<pi> 1 = st ?\<pi> 0 \<and> st ?\<pi> 0 [0] \<noteq> None
      \<and> fstat ?M ?\<pi> 0 0 = Some Stale \<and> fstat ?M ?\<pi> 1 0 = Some Fresh
      \<and> blockp ?M ?\<pi> 0 [0] = None \<and> blockp ?M ?\<pi> 1 [0] = st ?\<pi> 1 [0]"
    by (simp add: is_trace_def st_def fstat_def blockp_def fresh_0 fresh_Suc)
  then show ?thesis by (intro exI)
qed

text \<open>The value of a factor can change in a Tick entry and be read as fresh on the strength
  of the earlier arrival. So the arrival is a command of the status, and not a joint
  assignment of the value and the status: the value is an independent variable.\<close>

theorem value_without_arrival_reads_fresh:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f.
   is_trace \<pi> \<and> 2 < length \<pi> \<and> evt (\<pi> ! 1) = Arrival [f] \<and> evt (\<pi> ! 2) = Tick
   \<and> st \<pi> 2 [f] \<noteq> None \<and> st \<pi> 2 [f] \<noteq> st \<pi> 1 [f]
   \<and> fstat M \<pi> 2 f = Some Fresh \<and> blockp M \<pi> 2 [f] = st \<pi> 2 [f]"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), ([[0] \<mapsto> ABool True], 1, Arrival [0]), ([[0] \<mapsto> ABool False], 2, Tick)]
    :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (5 :: int)"
  have "fresh 5 [0] ?\<pi> 2"
    unfolding fresh_def by (intro exI[of _ 1]) (simp add: time_def)
  then have "is_trace ?\<pi> \<and> 2 < length ?\<pi> \<and> evt (?\<pi> ! 1) = Arrival [0] \<and> evt (?\<pi> ! 2) = Tick
      \<and> st ?\<pi> 2 [0] \<noteq> None \<and> st ?\<pi> 2 [0] \<noteq> st ?\<pi> 1 [0]
      \<and> fstat ?M ?\<pi> 2 0 = Some Fresh \<and> blockp ?M ?\<pi> 2 [0] = st ?\<pi> 2 [0]"
    by (simp add: is_trace_def st_def fstat_def blockp_def)
  then show ?thesis by (intro exI)
qed


section \<open>The status is derived and changes with time\<close>

text \<open>A stale status does not become fresh without an arrival.\<close>

theorem tick_keeps_status:
  "evt (\<pi> ! Suc j) \<noteq> Arrival [f] \<Longrightarrow> time \<pi> j \<le> time \<pi> (Suc j) \<Longrightarrow> fstat M \<pi> j f = Some Stale
   \<Longrightarrow> fstat M \<pi> (Suc j) f = Some Stale"
proof -
  assume no_arrival: "evt (\<pi> ! Suc j) \<noteq> Arrival [f]" and le: "time \<pi> j \<le> time \<pi> (Suc j)"
    and stale: "fstat M \<pi> j f = Some Stale"
  from stale obtain m where M: "M f = Some m" and not_fresh: "\<not> fresh m [f] \<pi> j"
    by (auto simp: fstat_def split: option.splits if_splits)
  have "\<not> fresh m [f] \<pi> (Suc j)"
  proof
    assume "fresh m [f] \<pi> (Suc j)"
    then obtain i where i: "i \<le> Suc j" "evt (\<pi> ! i) = Arrival [f]" "time \<pi> (Suc j) - time \<pi> i \<le> m"
      unfolding fresh_def by blast
    from i(2) no_arrival have "i \<noteq> Suc j" by auto
    with i(1) have "i \<le> j" by simp
    moreover from i(3) le have "time \<pi> j - time \<pi> i \<le> m" by simp
    ultimately have "fresh m [f] \<pi> j"
      unfolding fresh_def using i(2) by blast
    with not_fresh show False ..
  qed
  with M show "fstat M \<pi> (Suc j) f = Some Stale"
    by (simp add: fstat_def)
qed

text \<open>A fresh status becomes stale only when time passes, and no command is needed for it:
  the status is derived from the times and events of the trace.\<close>

theorem fresh_expires_only_by_time:
  "fstat M \<pi> j f = Some Fresh \<Longrightarrow> fstat M \<pi> (Suc j) f = Some Stale \<Longrightarrow> time \<pi> j < time \<pi> (Suc j)"
proof -
  assume fresh_j: "fstat M \<pi> j f = Some Fresh" and stale: "fstat M \<pi> (Suc j) f = Some Stale"
  from fresh_j obtain m where M: "M f = Some m" and fr: "fresh m [f] \<pi> j"
    by (auto simp: fstat_def split: option.splits if_splits)
  from stale M have not_fresh: "\<not> fresh m [f] \<pi> (Suc j)"
    by (auto simp: fstat_def split: if_splits)
  from fr obtain i where i: "i \<le> j" "evt (\<pi> ! i) = Arrival [f]" "time \<pi> j - time \<pi> i \<le> m"
    unfolding fresh_def by blast
  from i(1) have "i \<le> Suc j" by simp
  with not_fresh i(2) have "\<not> time \<pi> (Suc j) - time \<pi> i \<le> m"
    unfolding fresh_def by blast
  with i(3) show "time \<pi> j < time \<pi> (Suc j)" by simp
qed

text \<open>It does so at a clock tick, with the data of the entry unchanged: no command changes
  the status here, only the time of the entry, and with the status what is read.\<close>

lemma status_expires_at_a_tick:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f.
   is_trace \<pi> \<and> 1 < length \<pi> \<and> evt (\<pi> ! 1) = Tick \<and> st \<pi> 1 = st \<pi> 0 \<and> st \<pi> 0 [f] \<noteq> None
   \<and> fstat M \<pi> 0 f = Some Fresh \<and> fstat M \<pi> 1 f = Some Stale
   \<and> blockp M \<pi> 0 [f] = st \<pi> 0 [f] \<and> blockp M \<pi> 1 [f] = None"
proof -
  let ?\<pi> = "[([[0] \<mapsto> ABool True], 0, Arrival [0]), ([[0] \<mapsto> ABool True], 10, Tick)]
    :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (5 :: int)"
  have "is_trace ?\<pi> \<and> 1 < length ?\<pi> \<and> evt (?\<pi> ! 1) = Tick \<and> st ?\<pi> 1 = st ?\<pi> 0 \<and> st ?\<pi> 0 [0] \<noteq> None
      \<and> fstat ?M ?\<pi> 0 0 = Some Fresh \<and> fstat ?M ?\<pi> 1 0 = Some Stale
      \<and> blockp ?M ?\<pi> 0 [0] = st ?\<pi> 0 [0] \<and> blockp ?M ?\<pi> 1 [0] = None"
    by (simp add: is_trace_def st_def fstat_def blockp_def fresh_0 fresh_Suc time_def)
  then show ?thesis by (intro exI)
qed

text \<open>So the status is not a variable that commands change, as the statuses of part A are:
  its next value is not determined by its value, the event and the data. Two traces with the
  same status at entry 0, the same event and the same data at entry 1 give different statuses
  there, because the times of the entries differ.\<close>

lemma status_is_not_stored:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) \<pi>' M f.
   is_trace \<pi> \<and> is_trace \<pi>' \<and> 1 < length \<pi> \<and> 1 < length \<pi>'
   \<and> fstat M \<pi> 0 f = fstat M \<pi>' 0 f \<and> evt (\<pi> ! 1) = evt (\<pi>' ! 1) \<and> st \<pi> 1 = st \<pi>' 1
   \<and> fstat M \<pi> 1 f \<noteq> fstat M \<pi>' 1 f"
proof -
  let ?\<pi> = "[([[0] \<mapsto> ABool True], 0, Arrival [0]), ([[0] \<mapsto> ABool True], 1, Tick)]
    :: (nat list, atom, nat, nat) itrace"
  let ?\<pi>' = "[([[0] \<mapsto> ABool True], 0, Arrival [0]), ([[0] \<mapsto> ABool True], 10, Tick)]
    :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (5 :: int)"
  have "is_trace ?\<pi> \<and> is_trace ?\<pi>' \<and> 1 < length ?\<pi> \<and> 1 < length ?\<pi>'
      \<and> fstat ?M ?\<pi> 0 0 = fstat ?M ?\<pi>' 0 0 \<and> evt (?\<pi> ! 1) = evt (?\<pi>' ! 1) \<and> st ?\<pi> 1 = st ?\<pi>' 1
      \<and> fstat ?M ?\<pi> 1 0 \<noteq> fstat ?M ?\<pi>' 1 0"
    by (simp add: is_trace_def st_def fstat_def fresh_0 fresh_Suc time_def)
  then show ?thesis by (intro exI)
qed


section \<open>Reading through the status, and DEFAULT\<close>

text \<open>Reading through the statuses only removes values: what is stale becomes unknown.\<close>

lemma read_through_le: "read_through \<sigma> \<tau> \<sqsubseteq> \<sigma>"
  unfolding info_le_def read_through_def by (auto split: list.splits if_splits)

text \<open>So, by T2 of the core, a definite value of a condition without PRESENT and DEFAULT that
  was read through the statuses is not overturned by whatever values the stale factors have
  when they are read again.\<close>

lemma read_through_stale_safe:
  assumes "present_free e" and "eval e (read_through \<sigma> \<tau>) = Some b"
    and "\<And>f q. \<tau> f \<noteq> Some Stale \<Longrightarrow> \<sigma>' (f # q) = \<sigma> (f # q)" and "\<sigma>' [] = \<sigma> []"
  shows "eval e \<sigma>' = Some b"
proof -
  have "read_through \<sigma> \<tau> \<sqsubseteq> \<sigma>'"
    unfolding info_le_def
  proof
    fix p assume p: "p \<in> dom (read_through \<sigma> \<tau>)"
    show "\<sigma>' p = read_through \<sigma> \<tau> p"
    proof (cases p)
      case Nil
      with assms(4) show ?thesis by (simp add: read_through_def)
    next
      case (Cons f q)
      with p have "\<tau> f \<noteq> Some Stale"
        by (auto simp: read_through_def domIff)
      with assms(3) Cons show ?thesis by (simp add: read_through_def)
    qed
  qed
  from T2_monotone[OF assms(1) this assms(2)] show ?thesis .
qed

text \<open>The theorem blockp_stale_safe of the core is this statement for the state of an entry
  and the statuses of freshness at it: it follows from blockp_is_read_through.\<close>

lemma blockp_stale_safe_by_status:
  assumes "present_free e" and "eval e (blockp M \<pi> j) = Some b"
    and "\<And>f q. M f = None \<or> (\<exists>m. M f = Some m \<and> fresh m [f] \<pi> j) \<Longrightarrow> \<sigma>' (f # q) = st \<pi> j (f # q)"
    and "\<sigma>' [] = st \<pi> j []"
  shows "eval e \<sigma>' = Some b"
proof (rule read_through_stale_safe[where \<sigma> = "st \<pi> j" and \<tau> = "fstat M \<pi> j", OF assms(1)])
  from assms(2) show "eval e (read_through (st \<pi> j) (fstat M \<pi> j)) = Some b"
    by (simp add: blockp_is_read_through)
next
  fix f q assume "fstat M \<pi> j f \<noteq> Some Stale"
  then have "M f = None \<or> (\<exists>m. M f = Some m \<and> fresh m [f] \<pi> j)"
    by (auto simp: fstat_def split: option.splits if_splits)
  then show "\<sigma>' (f # q) = st \<pi> j (f # q)" by (rule assms(3))
next
  show "\<sigma>' [] = st \<pi> j []" by (rule assms(4))
qed

text \<open>DEFAULT puts a value in the place of the unknown, so with it the guarantee fails, as
  in T3_default_not_monotone and default_breaks_stability of the core: the condition
  DEFAULT(f, w) = w is true while the status of f is stale and false once it is fresh, for a
  value of f other than w. A definite value is overturned by the change of a status alone.\<close>

lemma default_through_status_overturned:
  fixes v w :: "'v :: value_order"
  assumes "v \<noteq> w"
  shows "eval (EEq (VDefault [f] (VConst w)) (VConst w)) (read_through [[f] \<mapsto> v] (\<lambda>g. Some Stale))
           = Some True"
    and "eval (EEq (VDefault [f] (VConst w)) (VConst w)) (read_through [[f] \<mapsto> v] (\<lambda>g. Some Fresh))
           = Some False"
  using assms by (simp_all add: read_through_def)

text \<open>PRESENT is the other exception of the core (T3, blockp_stale_absent): read through
  the statuses it answers a definite "no" for a stale factor that has a value, and "yes" once
  the status is fresh, like the total status atom of part A.\<close>

lemma present_through_status_overturned:
  "eval (EPresent [f]) (read_through [[f] \<mapsto> v] (\<lambda>g. Some Stale)) = Some False"
  "eval (EPresent [f]) (read_through [[f] \<mapsto> v] (\<lambda>g. Some Fresh)) = Some True"
  by (simp_all add: read_through_def domIff)


section \<open>Probes of part B\<close>

lemma blockp_is_read_through_witness:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M j f g h.
   is_trace \<pi> \<and> j < length \<pi> \<and> fstat M \<pi> j f = Some Fresh \<and> fstat M \<pi> j g = Some Stale \<and> M h = None
   \<and> st \<pi> j [g] \<noteq> None \<and> st \<pi> j [h] \<noteq> None \<and> blockp M \<pi> j \<noteq> st \<pi> j"
proof -
  let ?\<pi> = "[([[1] \<mapsto> ABool True, [2] \<mapsto> ABool True], 0, Arrival [0])] :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. if f = 2 then None else Some (0 :: int)"
  have "blockp ?M ?\<pi> 0 \<noteq> st ?\<pi> 0"
  proof
    assume "blockp ?M ?\<pi> 0 = st ?\<pi> 0"
    then have "blockp ?M ?\<pi> 0 [1] = st ?\<pi> 0 [1]" by (rule fun_cong)
    then show False by (simp add: blockp_def fresh_def st_def)
  qed
  then have "is_trace ?\<pi> \<and> 0 < length ?\<pi> \<and> fstat ?M ?\<pi> 0 0 = Some Fresh \<and> fstat ?M ?\<pi> 0 1 = Some Stale
      \<and> ?M 2 = None \<and> st ?\<pi> 0 [1] \<noteq> None \<and> st ?\<pi> 0 [2] \<noteq> None \<and> blockp ?M ?\<pi> 0 \<noteq> st ?\<pi> 0"
    by (simp add: is_trace_def fstat_def fresh_def st_def)
  then show ?thesis by (intro exI)
qed

lemma fstat_reads_only_times_events_witness:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) \<pi>' M j f.
   is_trace \<pi> \<and> is_trace \<pi>' \<and> j < length \<pi> \<and> j < length \<pi>'
   \<and> (\<forall>i \<le> j. evt (\<pi> ! i) = evt (\<pi>' ! i) \<and> time \<pi> i = time \<pi>' i)
   \<and> st \<pi> j \<noteq> st \<pi>' j \<and> fstat M \<pi> j f \<noteq> None"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), ([[0] \<mapsto> ABool True], 1, Arrival [0])] :: (nat list, atom, nat, nat) itrace"
  let ?\<pi>' = "[(Map.empty, 0, Tick), ([[0] \<mapsto> ABool False], 1, Arrival [0])] :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (0 :: int)"
  have "st ?\<pi> 1 \<noteq> st ?\<pi>' 1"
  proof
    assume "st ?\<pi> 1 = st ?\<pi>' 1"
    then have "st ?\<pi> 1 [0] = st ?\<pi>' 1 [0]" by (rule fun_cong)
    then show False by (simp add: st_def)
  qed
  then have "is_trace ?\<pi> \<and> is_trace ?\<pi>' \<and> 1 < length ?\<pi> \<and> 1 < length ?\<pi>'
      \<and> (\<forall>i \<le> 1. evt (?\<pi> ! i) = evt (?\<pi>' ! i) \<and> time ?\<pi> i = time ?\<pi>' i)
      \<and> st ?\<pi> 1 \<noteq> st ?\<pi>' 1 \<and> fstat ?M ?\<pi> 1 0 \<noteq> None"
    by (auto simp: is_trace_def fstat_def time_def le_Suc_eq)
  then show ?thesis by (intro exI)
qed

lemma tick_keeps_status_witness:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f j.
   is_trace \<pi> \<and> Suc j < length \<pi> \<and> evt (\<pi> ! Suc j) \<noteq> Arrival [f] \<and> time \<pi> j \<le> time \<pi> (Suc j)
   \<and> fstat M \<pi> j f = Some Stale"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), (Map.empty, 1, Tick)] :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (0 :: int)"
  have "is_trace ?\<pi> \<and> Suc 0 < length ?\<pi> \<and> evt (?\<pi> ! Suc 0) \<noteq> Arrival [0] \<and> time ?\<pi> 0 \<le> time ?\<pi> (Suc 0)
      \<and> fstat ?M ?\<pi> 0 0 = Some Stale"
    by (simp add: is_trace_def fstat_def fresh_def time_def)
  then show ?thesis by (intro exI)
qed

lemma fresh_expires_only_by_time_witness:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f j.
   is_trace \<pi> \<and> Suc j < length \<pi> \<and> fstat M \<pi> j f = Some Fresh \<and> fstat M \<pi> (Suc j) f = Some Stale"
proof -
  let ?\<pi> = "[(Map.empty, 0, Arrival [0]), (Map.empty, 10, Tick)] :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (5 :: int)"
  have "is_trace ?\<pi> \<and> Suc 0 < length ?\<pi> \<and> fstat ?M ?\<pi> 0 0 = Some Fresh \<and> fstat ?M ?\<pi> (Suc 0) 0 = Some Stale"
    by (simp add: is_trace_def fstat_def fresh_0 fresh_Suc time_def)
  then show ?thesis by (intro exI)
qed

end
