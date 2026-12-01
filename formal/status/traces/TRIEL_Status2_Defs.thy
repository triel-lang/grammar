(*  Title:      TRIEL_Status2_Defs.thy
    Purpose:    The definitions of part 2 of the statuses of facts. It extends the definitions
                of TRIEL_Status_Defs from one state to traces, the verdicts of prohibitions
                and the monitor, and defines the value that a decision under ON_STALE BLOCK
                reads. The theorems about these definitions are in TRIEL_Status2_Traces and
                TRIEL_Status2_Arrival. Written by the maintainers; its SHA-256 is checked in
                .github/workflows/status.yml.
*)

theory TRIEL_Status2_Defs
  imports TRIEL_Status.TRIEL_Status_Defs
begin

section \<open>Part A: statuses beside a trace\<close>

text \<open>The statuses of the entries of a trace: entry j has the statuses T j. A status is read
  by the conditions of a prohibition in the entry before the action, as values are.\<close>

type_synonym ('m, 'k) strace = "nat \<Rightarrow> ('m \<rightharpoonup> 'k)"

text \<open>A reader of extended conditions: xeval (total status atom) or xeval_b (status atom
  undefined while the status is not set).\<close>

type_synonym ('n, 'v, 'm, 'k) reader = "('n, 'v, 'm, 'k) xexpr \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> bool option"

definition xforbidden ::
  "('n, 'v, 'm, 'k) reader \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> ('n, 'v, 'm, 'k) xexpr
     \<Rightarrow> ('n, 'v, 't, 's, 'a) trace \<Rightarrow> ('m, 'k) strace \<Rightarrow> nat \<Rightarrow> bool" where
  "xforbidden R s a \<phi> \<pi> T j \<longleftrightarrow>
     1 \<le> j \<and> j < length \<pi> \<and> does s a (evt (\<pi> ! j)) \<and> R \<phi> (st \<pi> (j - 1), T (j - 1)) = Some True"

definition xpr_verdict ::
  "('n, 'v, 'm, 'k) reader \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> ('n, 'v, 'm, 'k) xexpr
     \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> ('m, 'k) strace \<Rightarrow> verdict" where
  "xpr_verdict R s a \<phi> \<pi> T =
     (if \<exists>j. xforbidden R s a \<phi> \<pi> T j then Breached (time \<pi> (LEAST j. xforbidden R s a \<phi> \<pi> T j))
      else Pending)"

text \<open>The monitor blocks the action unless the condition is known to be false.\<close>

definition xblocks :: "('n, 'v, 'm, 'k) reader \<Rightarrow> ('n, 'v, 'm, 'k) xexpr \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> bool" where
  "xblocks R \<phi> \<xi> \<longleftrightarrow> R \<phi> \<xi> \<noteq> Some False"

text \<open>Statuses T' keep the statuses T of the first n entries.\<close>

definition skeeps :: "('m, 'k) strace \<Rightarrow> ('m, 'k) strace \<Rightarrow> nat \<Rightarrow> bool" where
  "skeeps T T' n \<longleftrightarrow> (\<forall>j < n. T' j = T j)"

text \<open>Statuses T' refine the statuses T of the first n entries: a status that was set stays
  set to the same value, and a status that was not set may become set.\<close>

definition srefines :: "('m, 'k) strace \<Rightarrow> ('m, 'k) strace \<Rightarrow> nat \<Rightarrow> bool" where
  "srefines T T' n \<longleftrightarrow> (\<forall>j < n. T j \<subseteq>\<^sub>m T' j)"


section \<open>Part B: the value that a decision reads is a sample\<close>

text \<open>A sample of f: the value of f # q in the entry i of an arrival of f.\<close>

definition sample_at :: "('f list, 'v, 's, 'a) itrace \<Rightarrow> 'f \<Rightarrow> 'f list \<Rightarrow> nat \<Rightarrow> 'v \<Rightarrow> bool" where
  "sample_at \<pi> f q i v \<longleftrightarrow> i < length \<pi> \<and> evt (\<pi> ! i) = Arrival [f] \<and> st \<pi> i (f # q) = Some v"

text \<open>At the entry j, every value of a factor f under MAX_AGE (complex names f # q) is the
  sample of the last arrival of f at or before j. A host need not keep this at every entry of
  the trace it builds: an entry of the history keeps the data its decision read, and an arrival
  learned later may be placed before it. What a decision reads is its own entry.\<close>

definition reads_last_sample :: "('f \<Rightarrow> int option) \<Rightarrow> ('f list, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> bool" where
  "reads_last_sample M \<pi> j \<longleftrightarrow>
     (\<forall>f m q v. M f = Some m \<longrightarrow> st \<pi> j (f # q) = Some v
        \<longrightarrow> (\<exists>i \<le> j. sample_at \<pi> f q i v \<and> (\<forall>i'. i < i' \<longrightarrow> i' \<le> j \<longrightarrow> evt (\<pi> ! i') \<noteq> Arrival [f])))"

end
