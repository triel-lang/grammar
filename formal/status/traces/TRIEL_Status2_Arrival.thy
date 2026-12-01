(*  Title:      TRIEL_Status2_Arrival.thy
    Purpose:    Part 2 of the statuses of facts, the value that a decision reads: the value
                that a decision reads through blockp is a sample, when the entry of the
                decision reads the last sample of every factor under MAX_AGE. The theorems
                have the names and the statements that TRIEL_Status2_Statements restates;
                their probes follow them. The theory defines nothing; every lemma has a
                proof. It uses no theorem of TRIEL_Status2_Traces, so it does not import it.
*)

theory TRIEL_Status2_Arrival
  imports TRIEL_Status2_Defs
begin

section \<open>What blockp gives as fresh\<close>

text \<open>For a factor under MAX_AGE, blockp gives a value exactly when the factor is fresh at the
  entry, and the value is the one of the entry. Nothing here says where that value came from.\<close>

lemma blockp_Some_iff:
  "M f = Some m \<Longrightarrow> blockp M \<pi> j (f # q) = Some v \<longleftrightarrow> fresh m [f] \<pi> j \<and> st \<pi> j (f # q) = Some v"
  by (simp add: blockp_def)

text \<open>With reads_last_sample at the entry of the decision, the value is a sample: the value of
  the entry of the last arrival of the factor at or before the decision. That arrival is not
  earlier than the arrival that makes the factor fresh, so the sample is at most m old.\<close>

theorem blockp_reads_a_sample:
  "is_trace \<pi> \<Longrightarrow> j < length \<pi> \<Longrightarrow> reads_last_sample M \<pi> j \<Longrightarrow> M f = Some m
   \<Longrightarrow> blockp M \<pi> j (f # q) = Some v \<Longrightarrow> \<exists>i \<le> j. sample_at \<pi> f q i v \<and> time \<pi> j - time \<pi> i \<le> m"
proof -
  assume tr: "is_trace \<pi>" and jl: "j < length \<pi>" and rls: "reads_last_sample M \<pi> j"
    and M: "M f = Some m" and bp: "blockp M \<pi> j (f # q) = Some v"
  from bp have fr: "fresh m [f] \<pi> j" and val: "st \<pi> j (f # q) = Some v"
    by (simp_all add: blockp_Some_iff[of M f m, OF M])
  from rls M val obtain i where ij: "i \<le> j" and smp: "sample_at \<pi> f q i v"
    and last: "\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt (\<pi> ! i') \<noteq> Arrival [f]"
    unfolding reads_last_sample_def by blast
  from fr obtain i0 where i0j: "i0 \<le> j" and arr: "evt (\<pi> ! i0) = Arrival [f]"
    and age: "time \<pi> j - time \<pi> i0 \<le> m"
    unfolding fresh_def by blast
  have i0i: "i0 \<le> i"
  proof (rule ccontr)
    assume "\<not> i0 \<le> i"
    then have "i < i0" by simp
    with last i0j arr show False by blast
  qed
  have il: "i < length \<pi>" using ij jl by simp
  have "time \<pi> i0 \<le> time \<pi> i" by (rule time_mono[OF tr i0i il])
  with age have "time \<pi> j - time \<pi> i \<le> m" by simp
  with ij smp show "\<exists>i \<le> j. sample_at \<pi> f q i v \<and> time \<pi> j - time \<pi> i \<le> m" by blast
qed

text \<open>Without that premise the value need not be a sample. The factor arrives at entry 1 with
  the value True; at entry 2, a clock tick, the entry carries the value False. The factor is
  fresh there on the strength of the arrival, and blockp gives False, a value that no entry of
  an arrival of the factor carries.\<close>

theorem value_without_arrival_not_a_sample:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M j f q v m.
   is_trace \<pi> \<and> j < length \<pi> \<and> M f = Some m \<and> blockp M \<pi> j (f # q) = Some v \<and> \<not> (\<exists>i \<le> j. sample_at \<pi> f q i v)
   \<and> (\<exists>k \<le> j. 0 < k \<and> evt (\<pi> ! k) \<noteq> Arrival [f] \<and> st \<pi> k (f # q) \<noteq> st \<pi> (k - 1) (f # q))"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick), ([[0] \<mapsto> ABool True], 1, Arrival [0]), ([[0] \<mapsto> ABool False], 2, Tick)]
    :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (5 :: int)"
  have tr: "is_trace ?\<pi>" by (simp add: is_trace_def)
  have jl: "2 < length ?\<pi>" by simp
  have M: "?M 0 = Some 5" by simp
  have fr: "fresh 5 [0] ?\<pi> 2"
    unfolding fresh_def by (intro exI[of _ 1]) (simp add: time_def)
  have bp: "blockp ?M ?\<pi> 2 (0 # []) = Some (ABool False)"
    using fr by (simp add: blockp_def st_def)
  have ns: "\<not> (\<exists>i \<le> 2. sample_at ?\<pi> 0 [] i (ABool False))"
  proof
    assume "\<exists>i \<le> 2. sample_at ?\<pi> 0 [] i (ABool False)"
    then obtain i where i: "i \<le> 2" and s: "sample_at ?\<pi> 0 [] i (ABool False)" by blast
    from i have "i = 0 \<or> i = 1 \<or> i = 2" by arith
    with s show False by (auto simp: sample_at_def st_def)
  qed
  have ch: "\<exists>k \<le> 2. 0 < k \<and> evt (?\<pi> ! k) \<noteq> Arrival [0] \<and> st ?\<pi> k (0 # []) \<noteq> st ?\<pi> (k - 1) (0 # [])"
    by (rule exI[of _ 2]) (simp add: st_def)
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?M], rule exI[of _ 2], rule exI[of _ 0], rule exI[of _ "[]"],
        rule exI[of _ "ABool False"], rule exI[of _ 5], intro conjI)
       (rule tr jl M bp ns ch)+
qed


section \<open>The premise speaks of one entry\<close>

lemma sample_at_append: "i < length \<pi> \<Longrightarrow> sample_at (\<pi> @ \<rho>) f q i v \<longleftrightarrow> sample_at \<pi> f q i v"
  by (simp add: sample_at_def)

text \<open>reads_last_sample at the entry j reads the entries up to j only, so it is kept by every
  beginning of the trace that contains j.\<close>

theorem reads_last_sample_prefix:
  "j < length \<pi> \<Longrightarrow> reads_last_sample M (\<pi> @ \<rho>) j \<Longrightarrow> reads_last_sample M \<pi> j"
proof -
  assume jl: "j < length \<pi>" and r: "reads_last_sample M (\<pi> @ \<rho>) j"
  show "reads_last_sample M \<pi> j"
    unfolding reads_last_sample_def
  proof (intro allI impI)
    fix f m q v
    assume M: "M f = Some m" and val: "st \<pi> j (f # q) = Some v"
    from val jl have val': "st (\<pi> @ \<rho>) j (f # q) = Some v" by simp
    from r M val' obtain i where ij: "i \<le> j" and smp: "sample_at (\<pi> @ \<rho>) f q i v"
      and last: "\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt ((\<pi> @ \<rho>) ! i') \<noteq> Arrival [f]"
      unfolding reads_last_sample_def by blast
    have il: "i < length \<pi>" using ij jl by simp
    from smp have smp': "sample_at \<pi> f q i v" by (simp add: sample_at_append[OF il])
    have last': "\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt (\<pi> ! i') \<noteq> Arrival [f]"
    proof (intro allI impI)
      fix i' assume a: "i < i'" and b: "i' \<le> j"
      from last a b have ne: "evt ((\<pi> @ \<rho>) ! i') \<noteq> Arrival [f]" by blast
      from b jl have "(\<pi> @ \<rho>) ! i' = \<pi> ! i'" by (simp add: nth_append)
      with ne show "evt (\<pi> ! i') \<noteq> Arrival [f]" by simp
    qed
    from ij smp' last'
    show "\<exists>i \<le> j. sample_at \<pi> f q i v \<and> (\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt (\<pi> ! i') \<noteq> Arrival [f])"
      by blast
  qed
qed

text \<open>The converse: a continuation of the trace does not disturb the entry j either. So the
  premise of blockp_reads_a_sample is a property of the beginning of the trace up to the entry
  of the decision, and of nothing after it.\<close>

lemma reads_last_sample_extend:
  assumes jl: "j < length \<pi>" and r: "reads_last_sample M \<pi> j"
  shows "reads_last_sample M (\<pi> @ \<rho>) j"
  unfolding reads_last_sample_def
proof (intro allI impI)
  fix f m q v
  assume M: "M f = Some m" and val: "st (\<pi> @ \<rho>) j (f # q) = Some v"
  from val jl have val': "st \<pi> j (f # q) = Some v" by simp
  from r M val' obtain i where ij: "i \<le> j" and smp: "sample_at \<pi> f q i v"
    and last: "\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt (\<pi> ! i') \<noteq> Arrival [f]"
    unfolding reads_last_sample_def by blast
  have il: "i < length \<pi>" using ij jl by simp
  from smp have smp': "sample_at (\<pi> @ \<rho>) f q i v" by (simp add: sample_at_append[OF il])
  have last': "\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt ((\<pi> @ \<rho>) ! i') \<noteq> Arrival [f]"
  proof (intro allI impI)
    fix i' assume a: "i < i'" and b: "i' \<le> j"
    from last a b have ne: "evt (\<pi> ! i') \<noteq> Arrival [f]" by blast
    from b jl have "(\<pi> @ \<rho>) ! i' = \<pi> ! i'" by (simp add: nth_append)
    with ne show "evt ((\<pi> @ \<rho>) ! i') \<noteq> Arrival [f]" by simp
  qed
  from ij smp' last'
  show "\<exists>i \<le> j. sample_at (\<pi> @ \<rho>) f q i v
      \<and> (\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt ((\<pi> @ \<rho>) ! i') \<noteq> Arrival [f])"
    by blast
qed


section \<open>Probes of part B\<close>

text \<open>The trace of a host with a reading learned late (the case "late" of the self-test of
  check_host_traces.py). The factor 0 arrives at 10 with True and at 20 with False. Entry 3 is
  the tick of an earlier decision, taken at 30 when the host knew only the reading of 10: it
  carries True, so at entry 3 the value changes without an arrival. Entry 5 is the tick of the
  decision at 40: it carries the value of the last arrival, reads_last_sample holds there, and
  blockp gives False, the sample of entry 2, and not True, the sample of entry 1.\<close>

lemma blockp_reads_a_sample_witness:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) M j f q v m i v' h.
   is_trace \<pi> \<and> j < length \<pi> \<and> reads_last_sample M \<pi> j \<and> M f = Some m \<and> evt (\<pi> ! j) \<noteq> Arrival [f]
   \<and> i < j \<and> sample_at \<pi> f q i v' \<and> v' \<noteq> v \<and> blockp M \<pi> j (f # q) = Some v
   \<and> 0 < h \<and> h < j \<and> evt (\<pi> ! h) \<noteq> Arrival [f] \<and> st \<pi> h (f # q) \<noteq> st \<pi> (h - 1) (f # q)"
proof -
  let ?\<pi> = "[(Map.empty, 0, Tick),
              ([[0] \<mapsto> ABool True], 10, Arrival [0]),
              ([[0] \<mapsto> ABool False], 20, Arrival [0]),
              ([[0] \<mapsto> ABool True], 30, Tick),
              ([[0] \<mapsto> ABool True], 31, Deontic 0 0 MustNot),
              ([[0] \<mapsto> ABool False], 40, Tick),
              ([[0] \<mapsto> ABool False], 40, Deontic 0 0 MustNot)] :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (60 :: int)"
  have tr: "is_trace ?\<pi>" by (simp add: is_trace_def)
  have jl: "5 < length ?\<pi>" by simp
  have smp2: "sample_at ?\<pi> 0 [] 2 (ABool False)" by (simp add: sample_at_def st_def)
  have last: "\<forall>i'. 2 < i' \<longrightarrow> i' \<le> 5 \<longrightarrow> evt (?\<pi> ! i') \<noteq> Arrival [0]"
  proof (intro allI impI)
    fix i' :: nat assume "2 < i'" and "i' \<le> 5"
    then have "i' = 3 \<or> i' = 4 \<or> i' = 5" by arith
    then show "evt (?\<pi> ! i') \<noteq> Arrival [0]" by auto
  qed
  have rls: "reads_last_sample ?M ?\<pi> 5"
    unfolding reads_last_sample_def
  proof (intro allI impI)
    fix f :: nat and m :: int and q :: "nat list" and v :: atom
    assume val: "st ?\<pi> 5 (f # q) = Some v"
    from val have fq: "f # q = [0]" and veq: "v = ABool False"
      by (auto simp: st_def split: if_splits)
    from fq have f0: "f = 0" and q0: "q = []" by simp_all
    show "\<exists>i \<le> 5. sample_at ?\<pi> f q i v \<and> (\<forall>i'. i < i' \<longrightarrow> i' \<le> 5 \<longrightarrow> evt (?\<pi> ! i') \<noteq> Arrival [f])"
      unfolding f0 q0 veq using smp2 last by (intro exI[of _ 2]) simp
  qed
  have M: "?M 0 = Some 60" by simp
  have ne: "evt (?\<pi> ! 5) \<noteq> Arrival [0]" by simp
  have ij: "(1 :: nat) < 5" by simp
  have smp1: "sample_at ?\<pi> 0 [] 1 (ABool True)" by (simp add: sample_at_def st_def)
  have vv: "ABool True \<noteq> ABool False" by simp
  have fr: "fresh 60 [0] ?\<pi> 5"
    unfolding fresh_def by (intro exI[of _ 2]) (simp add: time_def)
  have bp: "blockp ?M ?\<pi> 5 (0 # []) = Some (ABool False)"
    using fr by (simp add: blockp_def st_def)
  have h0: "(0 :: nat) < 3" by simp
  have hj: "(3 :: nat) < 5" by simp
  have hne: "evt (?\<pi> ! 3) \<noteq> Arrival [0]" by simp
  have hch: "st ?\<pi> 3 (0 # []) \<noteq> st ?\<pi> (3 - 1) (0 # [])" by (simp add: st_def)
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?M], rule exI[of _ 5], rule exI[of _ 0], rule exI[of _ "[]"],
        rule exI[of _ "ABool False"], rule exI[of _ 60], rule exI[of _ 1], rule exI[of _ "ABool True"],
        rule exI[of _ 3], intro conjI)
       (rule tr jl rls M ne ij smp1 vv bp h0 hj hne hch)+
qed

text \<open>The premise of reads_last_sample_prefix can hold with a value at the entry and a trace
  that goes on after it.\<close>

lemma reads_last_sample_prefix_witness:
  "\<exists>(\<pi> :: (nat list, atom, nat, nat) itrace) \<rho> M j f m v.
   M f = Some m \<and> \<rho> \<noteq> [] \<and> j < length \<pi> \<and> st \<pi> j [f] = Some v \<and> reads_last_sample M (\<pi> @ \<rho>) j"
proof -
  let ?\<pi> = "[([[0] \<mapsto> ABool True], 0, Arrival [0])] :: (nat list, atom, nat, nat) itrace"
  let ?\<rho> = "[(Map.empty, 1, Tick)] :: (nat list, atom, nat, nat) itrace"
  let ?M = "\<lambda>f :: nat. Some (5 :: int)"
  have M: "?M 0 = Some 5" by simp
  have ne: "?\<rho> \<noteq> []" by simp
  have jl: "0 < length ?\<pi>" by simp
  have val: "st ?\<pi> 0 [0] = Some (ABool True)" by (simp add: st_def)
  have rls: "reads_last_sample ?M (?\<pi> @ ?\<rho>) 0"
    unfolding reads_last_sample_def
  proof (intro allI impI)
    fix f :: nat and m :: int and q :: "nat list" and v :: atom
    assume val: "st (?\<pi> @ ?\<rho>) 0 (f # q) = Some v"
    from val have fq: "f # q = [0]" and veq: "v = ABool True"
      by (auto simp: st_def split: if_splits)
    from fq have f0: "f = 0" and q0: "q = []" by simp_all
    show "\<exists>i \<le> 0. sample_at (?\<pi> @ ?\<rho>) f q i v
        \<and> (\<forall>i'. i < i' \<longrightarrow> i' \<le> 0 \<longrightarrow> evt ((?\<pi> @ ?\<rho>) ! i') \<noteq> Arrival [f])"
      unfolding f0 q0 veq by (simp add: sample_at_def st_def)
  qed
  show ?thesis
    by (rule exI[of _ ?\<pi>], rule exI[of _ ?\<rho>], rule exI[of _ ?M], rule exI[of _ 0], rule exI[of _ 0],
        rule exI[of _ 5], rule exI[of _ "ABool True"], intro conjI)
       (rule M ne jl val rls)+
qed

end
