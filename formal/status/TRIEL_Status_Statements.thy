(*  Title:      TRIEL_Status_Statements.thy
    Purpose:    The statements of the theorems of part 1 of the statuses of facts, as
                formal/status/README.md lists them, and of their probes. Each lemma below is
                proved only by the theorem of TRIEL_Status_Names or TRIEL_Status_Fresh with
                the given name (method fact). A theorem that is weaker than the statement
                (another premise, a narrower type, another constant) makes this theory fail.
                Written by the maintainers; its SHA-256 is checked in
                .github/workflows/status.yml.
*)

theory TRIEL_Status_Statements
  imports TRIEL_Status_Defs TRIEL_Status_Names TRIEL_Status_Fresh
begin

section \<open>Pins: the names below mean the constants of TRIEL_Status_Defs and of the core\<close>

lemma "xeval = TRIEL_Status_Defs.xeval" by (fact refl)
lemma "xeval_b = TRIEL_Status_Defs.xeval_b" by (fact refl)
lemma "status_free = TRIEL_Status_Defs.status_free" by (fact refl)
lemma "xpresent_free = TRIEL_Status_Defs.xpresent_free" by (fact refl)
lemma "lower = TRIEL_Status_Defs.lower" by (fact refl)
lemma "exec = TRIEL_Status_Defs.exec" by (fact refl)
lemma "exec_v = TRIEL_Status_Defs.exec_v" by (fact refl)
lemma "exec_s = TRIEL_Status_Defs.exec_s" by (fact refl)
lemma "vpart = TRIEL_Status_Defs.vpart" by (fact refl)
lemma "spart = TRIEL_Status_Defs.spart" by (fact refl)
lemma "rexec = TRIEL_Status_Defs.rexec" by (fact refl)
lemma "rvpart = TRIEL_Status_Defs.rvpart" by (fact refl)
lemma "rspart = TRIEL_Status_Defs.rspart" by (fact refl)
lemma "seval = TRIEL_Status_Defs.seval" by (fact refl)
lemma "fstat = TRIEL_Status_Defs.fstat" by (fact refl)
lemma "read_through = TRIEL_Status_Defs.read_through" by (fact refl)
lemma "blockp = TRIEL_Exec.blockp" by (fact refl)
lemma "time = TRIEL_Breach.time" by (fact refl)
lemma "evt = TRIEL_Trace.evt" by (fact refl)
lemma "st = TRIEL_Trace.st" by (fact refl)
lemma "is_trace = TRIEL_Trace.is_trace" by (fact refl)
lemma "eval = TRIEL_Core.eval" by (fact refl)
lemma "present_free = TRIEL_Core.present_free" by (fact refl)
lemma "(\<sqsubseteq>) = TRIEL_Core.info_le" by (fact refl)
lemma "(\<subseteq>\<^sub>m) = Map.map_le" by (fact refl)
lemma "(x :: atom) = (x :: TRIEL_Exec.atom)" by (fact refl)

section \<open>Part A\<close>

lemma "xeval (XBase e) (\<sigma>, \<tau>) = eval e \<sigma>"
  by (fact status_conservative)

lemma "lower (XBase e) = e"
  by (fact lower_XBase)

lemma "status_free \<phi> \<Longrightarrow> xeval \<phi> (\<sigma>, \<tau>) = eval (lower \<phi>) \<sigma>"
  by (fact status_free_conservative)

lemma "exec cs (\<sigma>, \<tau>) = (exec_v (vpart cs) \<sigma>, exec_s (spart cs) \<tau>)"
  by (fact exec_factorizes)

lemma "(\<forall>cs \<xi>. fold g cs \<xi> = (exec_v (concat (map pv cs)) (fst \<xi>), exec_s (concat (map ps cs)) (snd \<xi>)))
   \<longleftrightarrow> (\<forall>c \<xi>. g c \<xi> = (exec_v (pv c) (fst \<xi>), exec_s (ps c) (snd \<xi>)))"
  by (fact factorization_iff_no_side_effects)

lemma "status_free \<phi> \<Longrightarrow> vpart cs = vpart cs' \<Longrightarrow> xeval \<phi> (exec cs \<xi>) = xeval \<phi> (exec cs' \<xi>)"
  by (fact status_free_ignores_status_cmds)

lemma "spart cs = [] \<Longrightarrow> xeval (XStatus m k) (exec cs \<xi>) = xeval (XStatus m k) \<xi>"
  by (fact value_cmds_keep_status)

lemma "status_free \<phi> \<Longrightarrow> xpresent_free \<phi> \<Longrightarrow> \<sigma> \<sqsubseteq> \<sigma>' \<Longrightarrow> xeval \<phi> (\<sigma>, \<tau>) = Some b
   \<Longrightarrow> xeval \<phi> (\<sigma>', \<tau>') = Some b"
  by (fact monotone_carries_over)

lemma "\<exists>(\<sigma> :: (nat, atom) state) (\<tau> :: nat \<rightharpoonup> nat) \<tau>' m k.
   \<tau> \<subseteq>\<^sub>m \<tau>' \<and> xeval (XStatus m k) (\<sigma>, \<tau>) = Some False \<and> xeval (XStatus m k) (\<sigma>, \<tau>') = Some True"
  by (fact xstatus_total_not_mono)

lemma "xpresent_free \<phi> \<Longrightarrow> \<sigma> \<sqsubseteq> \<sigma>' \<Longrightarrow> \<tau> \<subseteq>\<^sub>m \<tau>' \<Longrightarrow> xeval_b \<phi> (\<sigma>, \<tau>) = Some b
   \<Longrightarrow> xeval_b \<phi> (\<sigma>', \<tau>') = Some b"
  by (fact xstatus_bot_mono)

lemma "\<exists>f g cs (\<xi> :: (nat, atom, nat, nat) xstate).
   rexec f g cs \<xi> \<noteq> (exec_v (rvpart cs) (fst \<xi>), exec_s (rspart cs) (snd \<xi>))"
  by (fact side_effect_breaks_factorization)

lemma "\<exists>f g cs (\<xi> :: (nat, atom, nat, nat) xstate) m k.
   rspart cs = [] \<and> xeval (XStatus m k) (rexec f g cs \<xi>) \<noteq> xeval (XStatus m k) \<xi>"
  by (fact side_effect_changes_status_formula)

lemma "\<exists>f g cs (\<xi> :: (nat, atom, nat, nat) xstate) (\<phi> :: (nat, atom, nat, nat) xexpr).
   status_free \<phi> \<and> rvpart cs = [] \<and> xeval \<phi> (rexec f g cs \<xi>) \<noteq> xeval \<phi> \<xi>"
  by (fact side_effect_breaks_status_free)

lemma "\<exists>a b (\<xi> :: (nat, atom, nat, nat) xstate). fst (seval (SAnd a b) \<xi>) \<noteq> fst (seval (SAnd b a) \<xi>)"
  by (fact side_effect_breaks_commutativity)

lemma "xeval (XAnd \<phi> \<psi>) \<xi> = xeval (XAnd \<psi> \<phi>) \<xi>"
  by (fact pure_and_commutes)

section \<open>Part B\<close>

lemma "blockp M \<pi> j = read_through (st \<pi> j) (fstat M \<pi> j)"
  by (fact blockp_is_read_through)

lemma "\<exists>(\<sigma> :: (nat list, atom) state) \<tau>\<^sub>1 \<tau>\<^sub>2 e. eval e (read_through \<sigma> \<tau>\<^sub>1) \<noteq> eval e (read_through \<sigma> \<tau>\<^sub>2)"
  by (fact read_through_depends_on_status)

lemma "(\<And>i. i \<le> j \<Longrightarrow> evt (\<pi> ! i) = evt (\<pi>' ! i) \<and> time \<pi> i = time \<pi>' i)
   \<Longrightarrow> fstat M \<pi> j = fstat M \<pi>' j"
  by (fact fstat_reads_only_times_events)

lemma "evt (\<pi> ! j) = Arrival [f] \<Longrightarrow> M f = Some m \<Longrightarrow> 0 \<le> m \<Longrightarrow> fstat M \<pi> j f = Some Fresh"
  by (fact arrival_sets_fresh)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f.
   is_trace \<pi> \<and> 1 < length \<pi> \<and> fstat M \<pi> 0 f = Some Stale \<and> evt (\<pi> ! 1) = Arrival [f] \<and> fstat M \<pi> 1 f = Some Fresh"
  by (fact arrival_changes_stale_to_fresh)

lemma "evt (\<pi> ! Suc j) \<noteq> Arrival [f] \<Longrightarrow> time \<pi> j \<le> time \<pi> (Suc j) \<Longrightarrow> fstat M \<pi> j f = Some Stale
   \<Longrightarrow> fstat M \<pi> (Suc j) f = Some Stale"
  by (fact tick_keeps_status)

lemma "fstat M \<pi> j f = Some Fresh \<Longrightarrow> fstat M \<pi> (Suc j) f = Some Stale \<Longrightarrow> time \<pi> j < time \<pi> (Suc j)"
  by (fact fresh_expires_only_by_time)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f.
   is_trace \<pi> \<and> 2 < length \<pi> \<and> evt (\<pi> ! 1) = Arrival [f] \<and> evt (\<pi> ! 2) = Tick
   \<and> st \<pi> 2 [f] \<noteq> None \<and> st \<pi> 2 [f] \<noteq> st \<pi> 1 [f]
   \<and> fstat M \<pi> 2 f = Some Fresh \<and> blockp M \<pi> 2 [f] = st \<pi> 2 [f]"
  by (fact value_without_arrival_reads_fresh)

section \<open>Probes: the premises of the theorems above can all hold, on concrete values\<close>

lemma "\<exists>(a :: (nat, atom, nat, nat) xexpr) b \<sigma> \<tau>.
   status_free (XAnd (XNot a) b) \<and> xeval (XAnd (XNot a) b) (\<sigma>, \<tau>) = Some True"
  by (fact status_free_conservative_witness)

lemma "\<exists>(cs :: (nat, atom, nat, nat) cmd list) cs' \<xi>.
   cs \<noteq> cs' \<and> vpart cs = vpart cs' \<and> (\<exists>m k. SC (SetStat m k) \<in> set cs)
   \<and> (\<exists>x v m k. Joint x v m k \<in> set cs) \<and> fst (exec cs \<xi>) \<noteq> fst \<xi>"
  by (fact status_free_ignores_status_cmds_witness)

lemma "\<exists>(cs :: (nat, atom, nat, nat) cmd list) \<xi>. cs \<noteq> [] \<and> spart cs = [] \<and> fst (exec cs \<xi>) \<noteq> fst \<xi>"
  by (fact value_cmds_keep_status_witness)

lemma "\<exists>(a :: (nat, atom, nat, nat) xexpr) c \<sigma> \<sigma>' \<tau> \<tau>' b.
   status_free (XAnd (XNot a) c) \<and> xpresent_free (XAnd (XNot a) c) \<and> \<sigma> \<sqsubseteq> \<sigma>' \<and> \<sigma> \<noteq> \<sigma>' \<and> \<tau> \<noteq> \<tau>'
   \<and> xeval (XAnd (XNot a) c) (\<sigma>, \<tau>) = Some b"
  by (fact monotone_carries_over_witness)

lemma "\<exists>(\<phi> :: (nat, atom, nat, nat) xexpr) \<sigma> \<sigma>' \<tau> \<tau>' b.
   \<not> status_free \<phi> \<and> xpresent_free \<phi> \<and> \<sigma> \<sqsubseteq> \<sigma>' \<and> \<tau> \<subseteq>\<^sub>m \<tau>' \<and> \<tau> \<noteq> \<tau>' \<and> xeval_b \<phi> (\<sigma>, \<tau>) = Some b"
  by (fact xstatus_bot_mono_witness)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M j f g h.
   is_trace \<pi> \<and> j < length \<pi> \<and> fstat M \<pi> j f = Some Fresh \<and> fstat M \<pi> j g = Some Stale \<and> M h = None
   \<and> st \<pi> j [g] \<noteq> None \<and> st \<pi> j [h] \<noteq> None \<and> blockp M \<pi> j \<noteq> st \<pi> j"
  by (fact blockp_is_read_through_witness)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) \<pi>' M j f.
   is_trace \<pi> \<and> is_trace \<pi>' \<and> j < length \<pi> \<and> j < length \<pi>'
   \<and> (\<forall>i \<le> j. evt (\<pi> ! i) = evt (\<pi>' ! i) \<and> time \<pi> i = time \<pi>' i)
   \<and> st \<pi> j \<noteq> st \<pi>' j \<and> fstat M \<pi> j f \<noteq> None"
  by (fact fstat_reads_only_times_events_witness)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f j.
   is_trace \<pi> \<and> Suc j < length \<pi> \<and> evt (\<pi> ! Suc j) \<noteq> Arrival [f] \<and> time \<pi> j \<le> time \<pi> (Suc j)
   \<and> fstat M \<pi> j f = Some Stale"
  by (fact tick_keeps_status_witness)

lemma "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M f j.
   is_trace \<pi> \<and> Suc j < length \<pi> \<and> fstat M \<pi> j f = Some Fresh \<and> fstat M \<pi> (Suc j) f = Some Stale"
  by (fact fresh_expires_only_by_time_witness)

end
