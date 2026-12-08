(*  Title:      TRIEL_Derived.thy
    Purpose:    Derived factors: names whose value at an entry of a trace is computed from
                the trace up to that entry. A reading gives every entry a state; the windows
                of entries (sliding and calendar); the strict sum and the count over a
                window; the total with the action that is about to be taken; an event at
                most k ago; a window counted from the first event, and from the first event
                after the last reset; the eight derived factors and the reading that gives
                a derived name its computed value. Every construct reads only the entries up
                to the current one (causal) and keeps a value it has when the recorded
                states carry more data (monotone); these two properties are what the
                theorems of the evaluator with derived factors need (TRIEL_Derived_Exec).
    SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
*)

theory TRIEL_Derived
  imports TRIEL_Penalty
begin

section \<open>Readings and derived traces\<close>

text \<open>A reading gives every entry of a trace a state. The evaluator already has one reading
  besides the recorded states: \<open>blockp M\<close> of TRIEL_Exec, which removes stale factors, and it
  computes every verdict on the trace \<open>btrace M \<pi>\<close> that carries these states. \<open>dtrace F \<pi>\<close> is
  the same construction for an arbitrary reading \<open>F\<close>.

  Two properties of a reading are what the theorems of the evaluator need:
  \<^item> \<open>causal F\<close>: the state of entry \<open>j\<close> depends only on the entries up to \<open>j\<close>;
  \<^item> \<open>dmono F\<close>: more data in the recorded states gives more data in the derived states.\<close>

type_synonym ('n, 'v, 's, 'a) reading = "('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> ('n, 'v) state"

definition causal :: "('n, 'v, 's, 'a) reading \<Rightarrow> bool" where
  "causal F \<longleftrightarrow> (\<forall>\<pi> \<rho> j. j < length \<pi> \<longrightarrow> F (\<pi> @ \<rho>) j = F \<pi> j)"

definition dmono :: "('n, 'v, 's, 'a) reading \<Rightarrow> bool" where
  "dmono F \<longleftrightarrow> (\<forall>\<pi> \<pi>' j. data_le \<pi> \<pi>' \<longrightarrow> j < length \<pi> \<longrightarrow> F \<pi> j \<sqsubseteq> F \<pi>' j)"

definition dtrace :: "('n, 'v, 's, 'a) reading \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> ('n, 'v, 's, 'a) itrace" where
  "dtrace F \<pi> = map (\<lambda>j. (F \<pi> j, time \<pi> j, evt (\<pi> ! j))) [0..<length \<pi>]"

lemma causalD: "causal F \<Longrightarrow> j < length \<pi> \<Longrightarrow> F (\<pi> @ \<rho>) j = F \<pi> j"
  by (simp add: causal_def)

lemma dmonoD: "dmono F \<Longrightarrow> data_le \<pi> \<pi>' \<Longrightarrow> j < length \<pi> \<Longrightarrow> F \<pi> j \<sqsubseteq> F \<pi>' j"
  by (simp add: dmono_def)

lemma dtrace_length [simp]: "length (dtrace F \<pi>) = length \<pi>"
  by (simp add: dtrace_def)

lemma dtrace_nth: "j < length \<pi> \<Longrightarrow> dtrace F \<pi> ! j = (F \<pi> j, time \<pi> j, evt (\<pi> ! j))"
  by (simp add: dtrace_def)

lemma dtrace_st [simp]: "j < length \<pi> \<Longrightarrow> st (dtrace F \<pi>) j = F \<pi> j"
  by (simp add: dtrace_nth st_def)

lemma dtrace_time [simp]: "j < length \<pi> \<Longrightarrow> time (dtrace F \<pi>) j = time \<pi> j"
  by (simp add: dtrace_nth time_def)

lemma dtrace_evt [simp]: "j < length \<pi> \<Longrightarrow> evt (dtrace F \<pi> ! j) = evt (\<pi> ! j)"
  by (simp add: dtrace_nth)

lemma dtrace_tstamps: "map tstamp (dtrace F \<pi>) = map tstamp \<pi>"
  by (rule nth_equalityI) (simp_all add: dtrace_nth time_def)

lemma dtrace_is_trace: "is_trace \<pi> \<Longrightarrow> is_trace (dtrace F \<pi>)"
proof -
  assume "is_trace \<pi>"
  moreover have "dtrace F \<pi> = [] \<longleftrightarrow> \<pi> = []"
    using dtrace_length[of F \<pi>] length_0_conv by metis
  ultimately show ?thesis by (simp add: is_trace_def dtrace_tstamps)
qed

text \<open>The recorded states are a reading, and its derived trace is the trace itself: the
  verdicts of the core are the verdicts of this reading.\<close>

definition raw :: "('n, 'v, 's, 'a) reading" where
  "raw \<pi> j = st \<pi> j"

lemma raw_causal: "causal raw"
  by (simp add: causal_def raw_def)

lemma raw_dmono: "dmono raw"
  by (simp add: dmono_def raw_def data_le_st)

lemma dtrace_raw: "dtrace raw \<pi> = \<pi>"
proof (rule nth_equalityI)
  show "length (dtrace raw \<pi>) = length \<pi>" by simp
next
  fix j assume "j < length (dtrace raw \<pi>)"
  then have j: "j < length \<pi>" by simp
  obtain \<sigma> \<tau> e where e: "\<pi> ! j = (\<sigma>, \<tau>, e)" by (cases "\<pi> ! j") auto
  show "dtrace raw \<pi> ! j = \<pi> ! j"
    using j e by (simp add: dtrace_nth raw_def st_def time_def)
qed

text \<open>For a causal reading, the derived trace of a longer trace begins with the derived trace
  of the shorter one, as \<open>btrace_prefix\<close> of TRIEL_Exec states for the blocked trace; and for a
  monotone reading, more data in the trace gives more data in the derived trace.\<close>

lemma dtrace_append:
  assumes "causal F"
  shows "\<exists>\<rho>'. dtrace F (\<pi> @ \<rho>) = dtrace F \<pi> @ \<rho>'"
proof -
  have "take (length \<pi>) (dtrace F (\<pi> @ \<rho>)) = dtrace F \<pi>"
  proof (rule nth_equalityI)
    show "length (take (length \<pi>) (dtrace F (\<pi> @ \<rho>))) = length (dtrace F \<pi>)" by simp
  next
    fix j assume "j < length (take (length \<pi>) (dtrace F (\<pi> @ \<rho>)))"
    then have j: "j < length \<pi>" by simp
    have "F (\<pi> @ \<rho>) j = F \<pi> j" by (rule causalD[OF assms j])
    with j show "take (length \<pi>) (dtrace F (\<pi> @ \<rho>)) ! j = dtrace F \<pi> ! j"
      by (simp add: dtrace_nth nth_append)
  qed
  then have "dtrace F (\<pi> @ \<rho>) = dtrace F \<pi> @ drop (length \<pi>) (dtrace F (\<pi> @ \<rho>))"
    by (metis append_take_drop_id)
  then show ?thesis by blast
qed

lemma dtrace_data_le:
  assumes "dmono F" and le: "data_le \<pi> \<pi>'"
  shows "data_le (dtrace F \<pi>) (dtrace F \<pi>')"
proof -
  have l: "length \<pi>' = length \<pi>" by (rule data_le_length[OF le])
  have "tstamp (dtrace F \<pi>' ! j) = tstamp (dtrace F \<pi> ! j) \<and> evt (dtrace F \<pi>' ! j) = evt (dtrace F \<pi> ! j)
      \<and> st (dtrace F \<pi>) j \<sqsubseteq> st (dtrace F \<pi>') j" if j: "j < length \<pi>" for j
    using j l data_le_time[OF le j] data_le_evt[OF le j] dmonoD[OF assms(1) le j]
    by (simp add: dtrace_nth)
  with l show ?thesis by (simp add: data_le_def)
qed

section \<open>Windows of entries\<close>

text \<open>A window is given by a relation \<open>R\<close> between the time of an entry and the time of the
  current entry, and by a predicate \<open>E\<close> on events that says which entries contribute.
  \<open>wentries R E \<pi> j\<close> lists the contributing entries of the window that ends at entry \<open>j\<close>:
  the entries \<open>i \<le> j\<close> whose event satisfies \<open>E\<close> and whose time is related to the time of
  \<open>j\<close>. The window reads only times and events.
  \<^item> \<open>sliding W\<close>: at most \<open>W\<close> time units before the current entry, the bound included, as
    \<open>fresh\<close> counts the age of a factor. In integer time the half-open window, an age
    strictly below \<open>W\<close>, is \<open>sliding (W - 1)\<close>.
  \<^item> \<open>calendar P \<phi>\<close>: in the same period of length \<open>P\<close> as the current entry, the periods
    starting at \<open>\<phi>\<close> modulo \<open>P\<close>. With times in seconds since 1970-01-01T00:00:00Z,
    \<open>calendar 86400 0\<close> is the calendar day of UTC.\<close>

type_synonym ('n, 's, 'a) evp = "('n, 's, 'a) event \<Rightarrow> bool"

definition sliding :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "sliding W ti tj \<longleftrightarrow> tj - ti \<le> W"

definition calendar :: "int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "calendar P \<phi> ti tj \<longleftrightarrow> (ti - \<phi>) div P = (tj - \<phi>) div P"

definition wentries :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> ('n, 's, 'a) evp \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> nat list" where
  "wentries R E \<pi> j = filter (\<lambda>i. E (evt (\<pi> ! i)) \<and> R (time \<pi> i) (time \<pi> j)) [0..<Suc j]"

lemma wentries_iff:
  "i \<in> set (wentries R E \<pi> j) \<longleftrightarrow> i \<le> j \<and> E (evt (\<pi> ! i)) \<and> R (time \<pi> i) (time \<pi> j)"
  by (auto simp: wentries_def less_Suc_eq_le simp del: upt_Suc)

lemma wentries_append:
  assumes j: "j < length \<pi>"
  shows "wentries R E (\<pi> @ \<rho>) j = wentries R E \<pi> j"
  unfolding wentries_def
proof (rule filter_cong[OF refl])
  fix i assume "i \<in> set [0..<Suc j]"
  then have "i \<le> j" by (simp add: less_Suc_eq_le del: upt_Suc)
  then have "i < length \<pi>" using j by simp
  then show "(E (evt ((\<pi> @ \<rho>) ! i)) \<and> R (time (\<pi> @ \<rho>) i) (time (\<pi> @ \<rho>) j))
      = (E (evt (\<pi> ! i)) \<and> R (time \<pi> i) (time \<pi> j))"
    using j by simp
qed

lemma wentries_data_le:
  assumes le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
  shows "wentries R E \<pi>' j = wentries R E \<pi> j"
  unfolding wentries_def
proof (rule filter_cong[OF refl])
  fix i assume "i \<in> set [0..<Suc j]"
  then have "i \<le> j" by (simp add: less_Suc_eq_le del: upt_Suc)
  then have i: "i < length \<pi>" using j by simp
  show "(E (evt (\<pi>' ! i)) \<and> R (time \<pi>' i) (time \<pi>' j)) = (E (evt (\<pi> ! i)) \<and> R (time \<pi> i) (time \<pi> j))"
    by (simp add: data_le_evt[OF le i] data_le_time[OF le i] data_le_time[OF le j])
qed

section \<open>The strict sum and the count over a window\<close>

text \<open>The strict sum of a list of summands, each a number or nothing: the sum if every
  summand is a number, and nothing otherwise. It is \<open>lift2\<close> of the amount of a penalty
  (TRIEL_Penalty) folded over the list; the empty sum is 0.\<close>

fun ssum :: "rat option list \<Rightarrow> rat option" where
  "ssum [] = Some 0"
| "ssum (x # xs) = lift2 (+) x (ssum xs)"

lemma ssum_None_iff: "ssum xs = None \<longleftrightarrow> None \<in> set xs"
  by (induction xs) (auto simp: lift2_None)

lemma ssum_Some: "None \<notin> set xs \<Longrightarrow> ssum xs = Some (sum_list (map the xs))"
proof (induction xs)
  case Nil
  show ?case by simp
next
  case (Cons x xs)
  then obtain v where "x = Some v" by (cases x) auto
  with Cons show ?case by simp
qed

text \<open>\<open>wsum num B x R E \<pi> j\<close>: the strict sum, over the window that ends at entry \<open>j\<close>, of the
  numbers that the name \<open>x\<close> has at the contributing entries, read through the reading \<open>B\<close>
  (the recorded states, or the states with stale factors removed). \<open>wcnt R E \<pi> j\<close>: the number
  of contributing entries.\<close>

definition wsum :: "('v \<Rightarrow> rat option) \<Rightarrow> ('n, 'v, 's, 'a) reading \<Rightarrow> 'n \<Rightarrow> (int \<Rightarrow> int \<Rightarrow> bool)
    \<Rightarrow> ('n, 's, 'a) evp \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> rat option" where
  "wsum num B x R E \<pi> j = ssum (map (\<lambda>i. Option.bind (B \<pi> i x) num) (wentries R E \<pi> j))"

definition wcnt :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> ('n, 's, 'a) evp \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> nat" where
  "wcnt R E \<pi> j = length (wentries R E \<pi> j)"

text \<open>Strict: the sum has no value exactly when a summand of the window has none.\<close>

theorem wsum_strict:
  "wsum num B x R E \<pi> j = None \<longleftrightarrow> (\<exists>i \<in> set (wentries R E \<pi> j). Option.bind (B \<pi> i x) num = None)"
proof -
  have "None \<in> set (map f xs) \<longleftrightarrow> (\<exists>i \<in> set xs. f i = None)" for f :: "nat \<Rightarrow> rat option" and xs
    by (induction xs) auto
  then show ?thesis by (simp add: wsum_def ssum_None_iff)
qed

theorem wsum_empty: "wentries R E \<pi> j = [] \<Longrightarrow> wsum num B x R E \<pi> j = Some 0"
  by (simp add: wsum_def)

text \<open>Causal: the sum at an entry does not change when entries are appended.\<close>

theorem wsum_causal:
  assumes "causal B" and j: "j < length \<pi>"
  shows "wsum num B x R E (\<pi> @ \<rho>) j = wsum num B x R E \<pi> j"
proof -
  have m: "map (\<lambda>i. Option.bind (B (\<pi> @ \<rho>) i x) num) (wentries R E \<pi> j)
      = map (\<lambda>i. Option.bind (B \<pi> i x) num) (wentries R E \<pi> j)"
  proof (rule map_cong[OF refl])
    fix i assume "i \<in> set (wentries R E \<pi> j)"
    then have "i < length \<pi>" using j by (simp add: wentries_iff)
    then show "Option.bind (B (\<pi> @ \<rho>) i x) num = Option.bind (B \<pi> i x) num"
      by (simp add: causalD[OF assms(1)])
  qed
  show ?thesis unfolding wsum_def wentries_append[OF j] m ..
qed

text \<open>Monotone in the data, as \<open>evalP_mono\<close>: a sum that has a value keeps it when the
  recorded states carry more data. The window itself does not move: it reads no data.\<close>

theorem wsum_mono:
  assumes "dmono B" and le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
    and s: "wsum num B x R E \<pi> j = Some q"
  shows "wsum num B x R E \<pi>' j = Some q"
proof -
  have m: "map (\<lambda>i. Option.bind (B \<pi>' i x) num) (wentries R E \<pi> j)
      = map (\<lambda>i. Option.bind (B \<pi> i x) num) (wentries R E \<pi> j)"
  proof (rule map_cong[OF refl])
    fix i assume i: "i \<in> set (wentries R E \<pi> j)"
    then have il: "i < length \<pi>" using j by (simp add: wentries_iff)
    have "wsum num B x R E \<pi> j \<noteq> None" using s by simp
    then have "Option.bind (B \<pi> i x) num \<noteq> None" using i by (auto simp: wsum_strict)
    then obtain v where v: "B \<pi> i x = Some v" by (cases "B \<pi> i x") auto
    have "B \<pi> i \<sqsubseteq> B \<pi>' i" by (rule dmonoD[OF assms(1) le il])
    moreover have "x \<in> dom (B \<pi> i)" using v by (simp add: domI)
    ultimately have "B \<pi>' i x = B \<pi> i x" by (simp add: info_le_def)
    with v have "B \<pi>' i x = Some v" by simp
    with v show "Option.bind (B \<pi>' i x) num = Option.bind (B \<pi> i x) num" by simp
  qed
  have "wsum num B x R E \<pi>' j = wsum num B x R E \<pi> j"
    unfolding wsum_def wentries_data_le[OF le j] m ..
  with s show ?thesis by simp
qed

theorem wcnt_causal: "j < length \<pi> \<Longrightarrow> wcnt R E (\<pi> @ \<rho>) j = wcnt R E \<pi> j"
  by (simp add: wcnt_def wentries_append)

theorem wcnt_data_indep: "data_le \<pi> \<pi>' \<Longrightarrow> j < length \<pi> \<Longrightarrow> wcnt R E \<pi>' j = wcnt R E \<pi> j"
  by (simp add: wcnt_def wentries_data_le)

section \<open>The total with the action that is about to be taken\<close>

text \<open>The monitor of a prohibition reads the condition in the state of the entry before the
  action (\<open>blocked_action\<close>), and the window that ends at that entry does not contain the
  action. A limit on a sum is a limit on the sum with the action about to be taken, so the
  condition needs that amount added. \<open>wtot\<close> is the window sum with the candidate: at an
  entry that itself contributes, the window sum, which already has its amount; at any other
  entry, the window sum plus the number that \<open>x\<close> has in the state of that entry, strictly.\<close>

definition wtot :: "('v \<Rightarrow> rat option) \<Rightarrow> ('n, 'v, 's, 'a) reading \<Rightarrow> 'n \<Rightarrow> (int \<Rightarrow> int \<Rightarrow> bool)
    \<Rightarrow> ('n, 's, 'a) evp \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> rat option" where
  "wtot num B x R E \<pi> j =
     (if E (evt (\<pi> ! j)) then wsum num B x R E \<pi> j
      else lift2 (+) (wsum num B x R E \<pi> j) (Option.bind (B \<pi> j x) num))"

lemma lift2_add_assoc:
  "lift2 (+) x (lift2 (+) y z) = lift2 (+) (lift2 (+) x y) (z :: rat option)"
  by (cases x; cases y; cases z) simp_all

lemma lift2_add_zero [simp]: "lift2 (+) (Some 0) y = (y :: rat option)" "lift2 (+) y (Some 0) = y"
  by (cases y; simp)+

lemma ssum_snoc: "ssum (xs @ [y]) = lift2 (+) (ssum xs) y"
  by (induction xs) (simp_all add: lift2_add_assoc)

theorem wtot_causal:
  assumes "causal B" and j: "j < length \<pi>"
  shows "wtot num B x R E (\<pi> @ \<rho>) j = wtot num B x R E \<pi> j"
  using j by (simp add: wtot_def wsum_causal[OF assms] causalD[OF assms])

theorem wtot_mono:
  assumes "dmono B" and le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
    and s: "wtot num B x R E \<pi> j = Some q"
  shows "wtot num B x R E \<pi>' j = Some q"
proof (cases "E (evt (\<pi> ! j))")
  case True
  with s have "wsum num B x R E \<pi> j = Some q" by (simp add: wtot_def)
  from wsum_mono[OF assms(1) le j this] True show ?thesis
    by (simp add: wtot_def data_le_evt[OF le j])
next
  case False
  with s obtain q1 q2 where q1: "wsum num B x R E \<pi> j = Some q1"
    and q2: "Option.bind (B \<pi> j x) num = Some q2" and q: "q = q1 + q2"
    by (cases "wsum num B x R E \<pi> j"; cases "Option.bind (B \<pi> j x) num") (auto simp: wtot_def)
  from q2 obtain v where v: "B \<pi> j x = Some v" by (cases "B \<pi> j x") auto
  have "B \<pi> j \<sqsubseteq> B \<pi>' j" by (rule dmonoD[OF assms(1) le j])
  moreover have "x \<in> dom (B \<pi> j)" using v by (simp add: domI)
  ultimately have "B \<pi>' j x = B \<pi> j x" by (simp add: info_le_def)
  with q2 wsum_mono[OF assms(1) le j q1] q False show ?thesis
    by (simp add: wtot_def data_le_evt[OF le j])
qed

section \<open>The first occurrence of an event\<close>

text \<open>An event of the core is an action of a subject, the arrival of a factor or a tick. A
  predicate \<open>E\<close> on events names the events that anchor a window or a deadline, for example
  \<open>does s a\<close> or \<open>\<lambda>e. e = Arrival x\<close>. \<open>first_ev E \<pi>\<close> is the first entry of the trace whose
  event satisfies \<open>E\<close>. It reads only events, so it is the same on every reading of the data,
  and once an entry is the first occurrence it stays the first occurrence.\<close>

definition first_ev :: "('n, 's, 'a) evp \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat option" where
  "first_ev E \<pi> = find (\<lambda>i. E (evt (\<pi> ! i))) [0..<length \<pi>]"

lemma first_ev_Some_iff:
  "first_ev E \<pi> = Some i \<longleftrightarrow> i < length \<pi> \<and> E (evt (\<pi> ! i)) \<and> (\<forall>k < i. \<not> E (evt (\<pi> ! k)))"
  by (simp add: first_ev_def find_upt_Some_iff)

lemma first_ev_None_iff: "first_ev E \<pi> = None \<longleftrightarrow> (\<forall>k < length \<pi>. \<not> E (evt (\<pi> ! k)))"
  by (simp add: first_ev_def find_upt_None_iff)

lemma first_ev_append:
  assumes "first_ev E \<pi> = Some i"
  shows "first_ev E (\<pi> @ \<rho>) = Some i"
proof -
  from assms have i: "i < length \<pi>" "E (evt (\<pi> ! i))" "\<forall>k < i. \<not> E (evt (\<pi> ! k))"
    by (simp_all add: first_ev_Some_iff)
  have "\<not> E (evt ((\<pi> @ \<rho>) ! k))" if "k < i" for k
  proof -
    have "k < length \<pi>" using that i(1) by simp
    then show ?thesis using i(3) that by simp
  qed
  with i show ?thesis by (simp add: first_ev_Some_iff)
qed

lemma first_ev_data_le:
  assumes le: "data_le \<pi> \<pi>'"
  shows "first_ev E \<pi>' = first_ev E \<pi>"
proof -
  have l: "length \<pi>' = length \<pi>" by (rule data_le_length[OF le])
  have e: "evt (\<pi>' ! k) = evt (\<pi> ! k)" if "k < length \<pi>" for k by (rule data_le_evt[OF le that])
  show ?thesis
  proof (cases "first_ev E \<pi>")
    case None
    then have "\<forall>k < length \<pi>. \<not> E (evt (\<pi> ! k))" by (simp add: first_ev_None_iff)
    then have "\<forall>k < length \<pi>'. \<not> E (evt (\<pi>' ! k))" using l e by simp
    then have "first_ev E \<pi>' = None" by (simp add: first_ev_None_iff)
    with None show ?thesis by simp
  next
    case (Some i)
    then have i: "i < length \<pi>" "E (evt (\<pi> ! i))" "\<forall>k < i. \<not> E (evt (\<pi> ! k))"
      by (simp_all add: first_ev_Some_iff)
    have "\<not> E (evt (\<pi>' ! k))" if "k < i" for k
    proof -
      have "k < length \<pi>" using that i(1) by simp
      then show ?thesis using i(3) that e by simp
    qed
    then have "first_ev E \<pi>' = Some i" using i l e by (simp add: first_ev_Some_iff)
    with Some show ?thesis by simp
  qed
qed

section \<open>An event at most k ago, and the phases of a window from the first event\<close>

text \<open>\<open>occurred_within E k \<pi> j\<close>: an event \<open>E\<close> at most \<open>k\<close> time units before entry \<open>j\<close>. This is
  \<open>fresh\<close> of the core with an arbitrary event in place of the arrival of a factor, and it is
  the count over the sliding window compared with 0. The window restarts at every
  occurrence.\<close>

definition occurred_within :: "('n, 's, 'a) evp \<Rightarrow> int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> bool" where
  "occurred_within E k \<pi> j \<longleftrightarrow> (\<exists>i \<le> j. E (evt (\<pi> ! i)) \<and> time \<pi> j - time \<pi> i \<le> k)"

theorem fresh_is_occurred_within: "fresh m x \<pi> j = occurred_within (\<lambda>e. e = Arrival x) m \<pi> j"
  by (simp add: fresh_def occurred_within_def)

theorem occurred_within_count: "occurred_within E k \<pi> j \<longleftrightarrow> 0 < wcnt (sliding k) E \<pi> j"
proof -
  have "0 < wcnt (sliding k) E \<pi> j \<longleftrightarrow> wentries (sliding k) E \<pi> j \<noteq> []" by (simp add: wcnt_def)
  also have "\<dots> \<longleftrightarrow> (\<exists>i. i \<in> set (wentries (sliding k) E \<pi> j))"
    by (cases "wentries (sliding k) E \<pi> j") auto
  also have "\<dots> \<longleftrightarrow> occurred_within E k \<pi> j"
    by (auto simp: wentries_iff sliding_def occurred_within_def)
  finally show ?thesis by simp
qed

lemma occurred_within_append:
  "j < length \<pi> \<Longrightarrow> occurred_within E k (\<pi> @ \<rho>) j = occurred_within E k \<pi> j"
  by (simp add: occurred_within_count wcnt_causal)

lemma occurred_within_data_le:
  "data_le \<pi> \<pi>' \<Longrightarrow> j < length \<pi> \<Longrightarrow> occurred_within E k \<pi>' j = occurred_within E k \<pi> j"
  by (simp add: occurred_within_count wcnt_data_indep)

text \<open>A window counted from the first occurrence of \<open>E\<close> has three phases at an entry: the
  event has not occurred yet; it occurred at most \<open>k\<close> ago; more than \<open>k\<close> has passed. The
  phase is defined at every entry, it reads only times and events, and the last phase is
  final.\<close>

datatype phase = NotYet | Running | Over

definition phase_at :: "('n, 's, 'a) evp \<Rightarrow> int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> phase" where
  "phase_at E k \<pi> j = (case first_ev E (take (Suc j) \<pi>) of
       None \<Rightarrow> NotYet
     | Some i \<Rightarrow> if time \<pi> j - time \<pi> i \<le> k then Running else Over)"

lemma first_ev_take_Some:
  assumes j: "j < length \<pi>"
  shows "first_ev E (take (Suc j) \<pi>) = Some i
    \<longleftrightarrow> i \<le> j \<and> E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m)))"
proof -
  have l: "length (take (Suc j) \<pi>) = Suc j" using j by simp
  have n: "take (Suc j) \<pi> ! m = \<pi> ! m" if "m \<le> j" for m using that by simp
  show ?thesis
  proof
    assume "first_ev E (take (Suc j) \<pi>) = Some i"
    then have a1: "i < Suc j" and a2: "E (evt (take (Suc j) \<pi> ! i))"
      and a3: "\<forall>m < i. \<not> E (evt (take (Suc j) \<pi> ! m))"
      unfolding first_ev_Some_iff l by blast+
    have ij: "i \<le> j" using a1 by simp
    have "\<not> E (evt (\<pi> ! m))" if "m < i" for m
    proof -
      have mj: "m \<le> j" using that ij by simp
      from a3 that have "\<not> E (evt (take (Suc j) \<pi> ! m))" by blast
      then show ?thesis using n[OF mj] by simp
    qed
    moreover have "E (evt (\<pi> ! i))" using a2 n[OF ij] by simp
    ultimately show "i \<le> j \<and> E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m)))" using ij by blast
  next
    assume b: "i \<le> j \<and> E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m)))"
    then have ij: "i \<le> j" and b2: "E (evt (\<pi> ! i))" and b3: "\<forall>m < i. \<not> E (evt (\<pi> ! m))" by blast+
    have c3: "\<forall>m < i. \<not> E (evt (take (Suc j) \<pi> ! m))"
    proof (intro allI impI)
      fix m assume m: "m < i"
      have mj: "m \<le> j" using m ij by simp
      from b3 m have "\<not> E (evt (\<pi> ! m))" by blast
      then show "\<not> E (evt (take (Suc j) \<pi> ! m))" using n[OF mj] by simp
    qed
    have c2: "E (evt (take (Suc j) \<pi> ! i))" using b2 n[OF ij] by simp
    have c1: "i < Suc j" using ij by simp
    from c1 c2 c3 show "first_ev E (take (Suc j) \<pi>) = Some i" unfolding first_ev_Some_iff l by blast
  qed
qed

lemma first_ev_take_None:
  assumes j: "j < length \<pi>"
  shows "first_ev E (take (Suc j) \<pi>) = None \<longleftrightarrow> (\<forall>i \<le> j. \<not> E (evt (\<pi> ! i)))"
proof -
  have l: "length (take (Suc j) \<pi>) = Suc j" using j by simp
  have "(\<forall>m < Suc j. \<not> E (evt (take (Suc j) \<pi> ! m))) \<longleftrightarrow> (\<forall>i \<le> j. \<not> E (evt (\<pi> ! i)))"
    by (auto simp: less_Suc_eq_le)
  with l show ?thesis by (simp add: first_ev_None_iff)
qed

theorem phase_notyet_iff:
  "j < length \<pi> \<Longrightarrow> phase_at E k \<pi> j = NotYet \<longleftrightarrow> (\<forall>i \<le> j. \<not> E (evt (\<pi> ! i)))"
  by (auto simp: phase_at_def first_ev_take_None[symmetric] split: option.splits)

theorem phase_over_iff:
  assumes "j < length \<pi>"
  shows "phase_at E k \<pi> j = Over
    \<longleftrightarrow> (\<exists>i \<le> j. E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m))) \<and> k < time \<pi> j - time \<pi> i)"
proof
  assume "phase_at E k \<pi> j = Over"
  then obtain i where "first_ev E (take (Suc j) \<pi>) = Some i" and "\<not> time \<pi> j - time \<pi> i \<le> k"
    by (auto simp: phase_at_def split: option.splits if_splits)
  then show "\<exists>i \<le> j. E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m))) \<and> k < time \<pi> j - time \<pi> i"
    using assms by (auto simp: first_ev_take_Some)
next
  assume "\<exists>i \<le> j. E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m))) \<and> k < time \<pi> j - time \<pi> i"
  then obtain i where i: "i \<le> j" "E (evt (\<pi> ! i))" "\<forall>m < i. \<not> E (evt (\<pi> ! m))" "k < time \<pi> j - time \<pi> i"
    by blast
  then have "first_ev E (take (Suc j) \<pi>) = Some i" using assms by (simp add: first_ev_take_Some)
  with i(4) show "phase_at E k \<pi> j = Over" by (simp add: phase_at_def)
qed

theorem phase_causal:
  assumes j: "j < length \<pi>"
  shows "phase_at E k (\<pi> @ \<rho>) j = phase_at E k \<pi> j"
proof -
  have t: "take (Suc j) (\<pi> @ \<rho>) = take (Suc j) \<pi>" using j by simp
  show ?thesis
  proof (cases "first_ev E (take (Suc j) \<pi>)")
    case None
    then show ?thesis unfolding phase_at_def t by simp
  next
    case (Some i)
    then have "i \<le> j" using j by (simp add: first_ev_take_Some)
    then have "time (\<pi> @ \<rho>) i = time \<pi> i" using j by simp
    moreover have "time (\<pi> @ \<rho>) j = time \<pi> j" using j by simp
    ultimately show ?thesis using Some unfolding phase_at_def t by simp
  qed
qed

lemma data_le_take:
  assumes le: "data_le \<pi> \<pi>'"
  shows "data_le (take n \<pi>) (take n \<pi>')"
proof -
  have l: "length \<pi>' = length \<pi>" by (rule data_le_length[OF le])
  have "tstamp (take n \<pi>' ! j) = tstamp (take n \<pi> ! j) \<and> evt (take n \<pi>' ! j) = evt (take n \<pi> ! j)
      \<and> st (take n \<pi>) j \<sqsubseteq> st (take n \<pi>') j" if "j < length \<pi>" "j < n" for j
    using that l data_le_tstamp[OF le that(1)] data_le_evt[OF le that(1)] data_le_st[OF le that(1)]
    by (simp add: st_def)
  with l show ?thesis by (simp add: data_le_def)
qed

theorem phase_data_indep:
  assumes le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
  shows "phase_at E k \<pi>' j = phase_at E k \<pi> j"
proof -
  have f: "first_ev E (take (Suc j) \<pi>') = first_ev E (take (Suc j) \<pi>)"
    by (rule first_ev_data_le[OF data_le_take[OF le]])
  show ?thesis
  proof (cases "first_ev E (take (Suc j) \<pi>)")
    case None
    then show ?thesis by (simp add: phase_at_def f)
  next
    case (Some i)
    then have "i \<le> j" using j by (simp add: first_ev_take_Some)
    then have "i < length \<pi>" using j by simp
    then show ?thesis using Some by (simp add: phase_at_def f data_le_time[OF le j] data_le_time[OF le])
  qed
qed

text \<open>Final: once more than \<open>k\<close> has passed since the first occurrence, this stays so at every
  later entry of a trace. A window that restarts at every occurrence (\<open>occurred_within\<close>,
  and so \<open>fresh\<close>) has no such property: a new occurrence opens it again.\<close>

theorem over_stays:
  assumes tr: "is_trace \<pi>" and jj: "j \<le> j'" and j': "j' < length \<pi>" and o: "phase_at E k \<pi> j = Over"
  shows "phase_at E k \<pi> j' = Over"
proof -
  have j: "j < length \<pi>" using jj j' by simp
  from o j obtain i where i: "i \<le> j" "E (evt (\<pi> ! i))" "\<forall>m < i. \<not> E (evt (\<pi> ! m))" "k < time \<pi> j - time \<pi> i"
    by (auto simp: phase_over_iff)
  have "time \<pi> j \<le> time \<pi> j'" by (rule time_mono[OF tr jj j'])
  with i jj have "i \<le> j' \<and> E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m))) \<and> k < time \<pi> j' - time \<pi> i"
    by simp
  then show ?thesis using j' by (auto simp: phase_over_iff)
qed

theorem notyet_before:
  assumes jj: "j \<le> j'" and j': "j' < length \<pi>" and n: "phase_at E k \<pi> j' = NotYet"
  shows "phase_at E k \<pi> j = NotYet"
proof -
  have j: "j < length \<pi>" using jj j' by simp
  from n j' have "\<forall>i \<le> j'. \<not> E (evt (\<pi> ! i))" by (simp add: phase_notyet_iff)
  with jj have "\<forall>i \<le> j. \<not> E (evt (\<pi> ! i))" by simp
  with j show ?thesis by (simp add: phase_notyet_iff)
qed

section \<open>A window from the first event after the last reset\<close>

text \<open>\<open>phase_since E R k \<pi> j\<close>: the phase of a window of length \<open>k\<close> counted from the first event
  \<open>E\<close> after the last reset event \<open>R\<close> up to entry \<open>j\<close>. A repeated \<open>E\<close> within a segment does
  not extend the window (as with \<open>phase_at\<close>); a reset \<open>R\<close> starts a new segment, so that a
  later \<open>E\<close> opens a new window (which \<open>phase_at\<close> does not do). An entry whose event is both
  \<open>R\<close> and \<open>E\<close> resets and is not counted. The reset is an event, not a value of a factor: the
  phase reads only events and times, so it does not depend on data. A reset that is only a
  change of a value (a factor becoming true again) is not covered.

  \<open>seg_start R \<pi> j\<close> is the first entry of the segment of \<open>j\<close>: the entry after the last \<open>R\<close>
  up to \<open>j\<close>, or 0 if there is none.\<close>

fun seg_start :: "('n, 's, 'a) evp \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> nat" where
  "seg_start R \<pi> 0 = (if R (evt (\<pi> ! 0)) then 1 else 0)"
| "seg_start R \<pi> (Suc j) = (if R (evt (\<pi> ! Suc j)) then Suc (Suc j) else seg_start R \<pi> j)"

lemma seg_start_le: "seg_start R \<pi> j \<le> Suc j"
  by (induction j) auto

lemma seg_start_no_reset:
  "seg_start R \<pi> j \<le> i \<Longrightarrow> i \<le> j \<Longrightarrow> \<not> R (evt (\<pi> ! i))"
proof (induction j arbitrary: i)
  case 0
  then show ?case by (auto split: if_splits)
next
  case (Suc j)
  show ?case
  proof (cases "R (evt (\<pi> ! Suc j))")
    case True
    from Suc.prems(1) True have "Suc (Suc j) \<le> i" by simp
    with Suc.prems(2) have False by linarith
    then show ?thesis ..
  next
    case False
    show ?thesis
    proof (cases "i = Suc j")
      case True
      with False show ?thesis by simp
    next
      case ne: False
      with Suc.prems(2) have ij: "i \<le> j" by simp
      from Suc.prems(1) False have "seg_start R \<pi> j \<le> i" by simp
      from Suc.IH[OF this ij] show ?thesis .
    qed
  qed
qed

lemma seg_start_reset:
  "0 < seg_start R \<pi> j \<Longrightarrow> seg_start R \<pi> j - 1 \<le> j \<and> R (evt (\<pi> ! (seg_start R \<pi> j - 1)))"
  by (induction j) (auto split: if_splits)

lemma seg_start_none: "(\<forall>i \<le> j. \<not> R (evt (\<pi> ! i))) \<Longrightarrow> seg_start R \<pi> j = 0"
proof (induction j)
  case 0
  then show ?case by simp
next
  case (Suc j)
  have "\<forall>i \<le> j. \<not> R (evt (\<pi> ! i))" using Suc.prems le_SucI by blast
  moreover have "\<not> R (evt (\<pi> ! Suc j))" using Suc.prems le_refl by blast
  ultimately show ?case using Suc.IH by simp
qed

lemma seg_start_append:
  "j < length \<pi> \<Longrightarrow> seg_start R (\<pi> @ \<rho>) j = seg_start R \<pi> j"
proof (induction j)
  case 0
  then show ?case by simp
next
  case (Suc j)
  have j: "j < length \<pi>" by (rule Suc_lessD[OF Suc.prems])
  show ?case using Suc.IH[OF j] Suc.prems by simp
qed

lemma seg_start_data_le:
  assumes le: "data_le \<pi> \<pi>'"
  shows "j < length \<pi> \<Longrightarrow> seg_start R \<pi>' j = seg_start R \<pi> j"
proof (induction j)
  case 0
  then show ?case by (simp add: data_le_evt[OF le])
next
  case (Suc j)
  have j: "j < length \<pi>" by (rule Suc_lessD[OF Suc.prems])
  show ?case using Suc.IH[OF j] Suc.prems by (simp add: data_le_evt[OF le])
qed

lemma seg_start_stable:
  "j \<le> j' \<Longrightarrow> (\<forall>m. j < m \<longrightarrow> m \<le> j' \<longrightarrow> \<not> R (evt (\<pi> ! m))) \<Longrightarrow> seg_start R \<pi> j' = seg_start R \<pi> j"
proof (induction j')
  case 0
  then show ?case by simp
next
  case (Suc j')
  show ?case
  proof (cases "j = Suc j'")
    case True
    then show ?thesis by simp
  next
    case False
    with Suc.prems(1) have jj: "j \<le> j'" by simp
    from Suc.prems(2) have "j < Suc j' \<longrightarrow> Suc j' \<le> Suc j' \<longrightarrow> \<not> R (evt (\<pi> ! Suc j'))" by blast
    with jj have nr: "\<not> R (evt (\<pi> ! Suc j'))" by (simp add: less_Suc_eq_le)
    have "\<forall>m. j < m \<longrightarrow> m \<le> j' \<longrightarrow> \<not> R (evt (\<pi> ! m))" using Suc.prems(2) le_SucI by blast
    from Suc.IH[OF jj this] nr show ?thesis by simp
  qed
qed

lemma find_seg_cong:
  assumes "\<forall>i. i \<le> j \<longrightarrow> P i = Q i"
  shows "find P [0..<Suc j] = find Q [0..<Suc j]"
proof (cases "find P [0..<Suc j]")
  case None
  then have "find Q [0..<Suc j] = None"
    using assms by (auto simp: find_upt_None_iff less_Suc_eq_le simp del: upt_Suc)
  with None show ?thesis by simp
next
  case (Some i)
  then have "find Q [0..<Suc j] = Some i"
    using assms by (auto simp: find_upt_Some_iff less_Suc_eq_le simp del: upt_Suc)
  with Some show ?thesis by simp
qed

definition phase_since :: "('n, 's, 'a) evp \<Rightarrow> ('n, 's, 'a) evp \<Rightarrow> int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> phase" where
  "phase_since E R k \<pi> j = (case find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j] of
       None \<Rightarrow> NotYet
     | Some i \<Rightarrow> if time \<pi> j - time \<pi> i \<le> k then Running else Over)"

text \<open>Without a reset up to \<open>j\<close>, the window is the window from the first event: the form
  from the first event is the special case with no reset.\<close>

theorem since_no_reset:
  assumes j: "j < length \<pi>" and nr: "\<forall>i \<le> j. \<not> R (evt (\<pi> ! i))"
  shows "phase_since E R k \<pi> j = phase_at E k \<pi> j"
proof -
  have s: "seg_start R \<pi> j = 0" by (rule seg_start_none[OF nr])
  have f: "find (\<lambda>i. 0 \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j] = first_ev E (take (Suc j) \<pi>)"
  proof (cases "first_ev E (take (Suc j) \<pi>)")
    case None
    with first_ev_take_None[OF j] have "\<forall>i \<le> j. \<not> E (evt (\<pi> ! i))" by simp
    then have "find (\<lambda>i. 0 \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j] = None"
      by (auto simp: find_upt_None_iff less_Suc_eq_le simp del: upt_Suc)
    with None show ?thesis by simp
  next
    case (Some i)
    with first_ev_take_Some[OF j] have "i \<le> j \<and> E (evt (\<pi> ! i)) \<and> (\<forall>m < i. \<not> E (evt (\<pi> ! m)))"
      by simp
    then have "find (\<lambda>i. 0 \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j] = Some i"
      by (auto simp: find_upt_Some_iff less_Suc_eq_le simp del: upt_Suc)
    with Some show ?thesis by simp
  qed
  show ?thesis unfolding phase_since_def phase_at_def s f ..
qed

text \<open>Causal: the phase at an entry does not change when the trace is extended.\<close>

theorem since_causal:
  assumes j: "j < length \<pi>"
  shows "phase_since E R k (\<pi> @ \<rho>) j = phase_since E R k \<pi> j"
proof -
  have s: "seg_start R (\<pi> @ \<rho>) j = seg_start R \<pi> j" by (rule seg_start_append[OF j])
  have e: "\<forall>i. i \<le> j \<longrightarrow> (seg_start R \<pi> j \<le> i \<and> E (evt ((\<pi> @ \<rho>) ! i))) = (seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i)))"
  proof (intro allI impI)
    fix i assume "i \<le> j"
    then have "i < length \<pi>" using j by linarith
    then show "(seg_start R \<pi> j \<le> i \<and> E (evt ((\<pi> @ \<rho>) ! i))) = (seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i)))" by simp
  qed
  have f: "find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt ((\<pi> @ \<rho>) ! i))) [0..<Suc j]
      = find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j]"
    by (rule find_seg_cong[OF e])
  show ?thesis
  proof (cases "find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j]")
    case None
    then show ?thesis unfolding phase_since_def s f by (simp del: upt_Suc)
  next
    case (Some i)
    then have "i < Suc j" by (simp add: find_upt_Some_iff del: upt_Suc)
    then have "i < length \<pi>" using j by linarith
    then have "time (\<pi> @ \<rho>) i = time \<pi> i" "time (\<pi> @ \<rho>) j = time \<pi> j" using j by simp_all
    with Some show ?thesis unfolding phase_since_def s f by (simp del: upt_Suc)
  qed
qed

text \<open>Independent of data: more data in the recorded states does not change the phase.\<close>

theorem since_data_indep:
  assumes le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
  shows "phase_since E R k \<pi>' j = phase_since E R k \<pi> j"
proof -
  have s: "seg_start R \<pi>' j = seg_start R \<pi> j" by (rule seg_start_data_le[OF le j])
  have e: "\<forall>i. i \<le> j \<longrightarrow> (seg_start R \<pi> j \<le> i \<and> E (evt (\<pi>' ! i))) = (seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i)))"
  proof (intro allI impI)
    fix i assume "i \<le> j"
    then have "i < length \<pi>" using j by linarith
    then show "(seg_start R \<pi> j \<le> i \<and> E (evt (\<pi>' ! i))) = (seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i)))" by (simp add: data_le_evt[OF le])
  qed
  have f: "find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi>' ! i))) [0..<Suc j]
      = find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j]"
    by (rule find_seg_cong[OF e])
  show ?thesis
  proof (cases "find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j]")
    case None
    then show ?thesis unfolding phase_since_def s f by (simp del: upt_Suc)
  next
    case (Some i)
    then have "i < Suc j" by (simp add: find_upt_Some_iff del: upt_Suc)
    then have "i < length \<pi>" using j by linarith
    then have "time \<pi>' i = time \<pi> i" "time \<pi>' j = time \<pi> j"
      using data_le_time[OF le] j by simp_all
    with Some show ?thesis unfolding phase_since_def s f by (simp del: upt_Suc)
  qed
qed

text \<open>Final within a segment: once the window is over, it stays over at every later entry
  of the trace up to the next reset. A reset starts a new segment on purpose.\<close>

theorem since_over_stays:
  assumes tr: "is_trace \<pi>" and jj: "j \<le> j'" and j': "j' < length \<pi>"
    and nr: "\<forall>m. j < m \<longrightarrow> m \<le> j' \<longrightarrow> \<not> R (evt (\<pi> ! m))"
    and o: "phase_since E R k \<pi> j = Over"
  shows "phase_since E R k \<pi> j' = Over"
proof -
  have s: "seg_start R \<pi> j' = seg_start R \<pi> j" by (rule seg_start_stable[OF jj nr])
  from o obtain i where f: "find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j] = Some i"
      and over: "\<not> time \<pi> j - time \<pi> i \<le> k"
    unfolding phase_since_def by (auto simp del: upt_Suc split: option.splits if_splits)
  from f have i: "i < Suc j \<and> (seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i)))
      \<and> (\<forall>l < i. \<not> (seg_start R \<pi> j \<le> l \<and> E (evt (\<pi> ! l))))"
    by (simp add: find_upt_Some_iff del: upt_Suc)
  have f': "find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j'] = Some i"
    using i jj by (auto simp: find_upt_Some_iff simp del: upt_Suc)
  have "time \<pi> j \<le> time \<pi> j'" by (rule time_mono[OF tr jj j'])
  with over have "\<not> time \<pi> j' - time \<pi> i \<le> k" by linarith
  with f' show ?thesis unfolding phase_since_def s by (simp del: upt_Suc)
qed

section \<open>Derived factors\<close>

text \<open>A derived factor is a name whose value at an entry is computed from the trace up to that
  entry. \<open>\<Delta>\<close> maps the derived names of a specification to their definitions, and
  \<open>dread \<dots> \<Delta> B\<close> is the reading that gives a derived name its computed value and every
  other name the value it has in the reading \<open>B\<close>. The parameters \<open>num\<close> and \<open>T\<close> read a value
  as a number and as a time (as in \<open>evalP\<close> and \<open>resolve\<close>), \<open>nv\<close> and \<open>bv\<close> turn a number and a
  truth value into a value.
  \<^item> \<open>DSum x R E\<close>: the strict sum of \<open>x\<close> over the window; no value if a summand has none.
  \<^item> \<open>DTot x R E\<close>: the strict sum with the candidate (\<open>wtot\<close>).
  \<^item> \<open>DCnt R E\<close>: the count of the window; always a value.
  \<^item> \<open>DRecent E k\<close>: an event \<open>E\<close> at most \<open>k\<close> ago; always a value.
  \<^item> \<open>DRunning E k\<close>: the first event \<open>E\<close> has occurred, at most \<open>k\<close> ago; always a value.
  \<^item> \<open>DOver E k\<close>: more than \<open>k\<close> since the first event \<open>E\<close>; always a value.
  \<^item> \<open>DSince E R k\<close>: the first event \<open>E\<close> after the last reset \<open>R\<close> has occurred, at most
    \<open>k\<close> ago; always a value.
  \<^item> \<open>DPast x k\<close>: the time of the entry is after the time that \<open>x\<close> holds, plus \<open>k\<close>; no value
    if \<open>x\<close> has none or is not a time.\<close>

datatype ('n, 's, 'a) dfactor =
    DSum 'n "int \<Rightarrow> int \<Rightarrow> bool" "('n, 's, 'a) event \<Rightarrow> bool"
  | DTot 'n "int \<Rightarrow> int \<Rightarrow> bool" "('n, 's, 'a) event \<Rightarrow> bool"
  | DCnt "int \<Rightarrow> int \<Rightarrow> bool" "('n, 's, 'a) event \<Rightarrow> bool"
  | DRecent "('n, 's, 'a) event \<Rightarrow> bool" int
  | DRunning "('n, 's, 'a) event \<Rightarrow> bool" int
  | DOver "('n, 's, 'a) event \<Rightarrow> bool" int
  | DSince "('n, 's, 'a) event \<Rightarrow> bool" "('n, 's, 'a) event \<Rightarrow> bool" int
  | DPast 'n int

fun dval :: "('v \<Rightarrow> rat option) \<Rightarrow> ('v \<Rightarrow> int option) \<Rightarrow> (rat \<Rightarrow> 'v) \<Rightarrow> (bool \<Rightarrow> 'v)
    \<Rightarrow> ('n, 'v, 's, 'a) reading \<Rightarrow> ('n, 's, 'a) dfactor \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> 'v option" where
  "dval num T nv bv B (DSum x R E) \<pi> j = map_option nv (wsum num B x R E \<pi> j)"
| "dval num T nv bv B (DTot x R E) \<pi> j = map_option nv (wtot num B x R E \<pi> j)"
| "dval num T nv bv B (DCnt R E) \<pi> j = Some (nv (of_nat (wcnt R E \<pi> j)))"
| "dval num T nv bv B (DRecent E k) \<pi> j = Some (bv (occurred_within E k \<pi> j))"
| "dval num T nv bv B (DRunning E k) \<pi> j = Some (bv (phase_at E k \<pi> j = Running))"
| "dval num T nv bv B (DOver E k) \<pi> j = Some (bv (phase_at E k \<pi> j = Over))"
| "dval num T nv bv B (DSince E R k) \<pi> j = Some (bv (phase_since E R k \<pi> j = Running))"
| "dval num T nv bv B (DPast x k) \<pi> j = map_option (\<lambda>t. bv (t + k < time \<pi> j)) (Option.bind (B \<pi> j x) T)"

definition dread :: "('v \<Rightarrow> rat option) \<Rightarrow> ('v \<Rightarrow> int option) \<Rightarrow> (rat \<Rightarrow> 'v) \<Rightarrow> (bool \<Rightarrow> 'v)
    \<Rightarrow> ('n \<Rightarrow> ('n, 's, 'a) dfactor option) \<Rightarrow> ('n, 'v, 's, 'a) reading \<Rightarrow> ('n, 'v, 's, 'a) reading" where
  "dread num T nv bv \<Delta> B \<pi> j = (\<lambda>x. case \<Delta> x of None \<Rightarrow> B \<pi> j x | Some d \<Rightarrow> dval num T nv bv B d \<pi> j)"

lemma dval_causal:
  assumes "causal B" and j: "j < length \<pi>"
  shows "dval num T nv bv B d (\<pi> @ \<rho>) j = dval num T nv bv B d \<pi> j"
  using j by (cases d)
    (simp_all add: wsum_causal[OF assms(1)] wtot_causal[OF assms(1)] wcnt_causal
       occurred_within_append phase_causal since_causal causalD[OF assms(1)])

lemma dval_dmono:
  assumes "dmono B" and le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
    and v: "dval num T nv bv B d \<pi> j = Some v"
  shows "dval num T nv bv B d \<pi>' j = Some v"
proof (cases d)
  case (DSum x R E)
  with v obtain q where q: "wsum num B x R E \<pi> j = Some q" and "v = nv q" by auto
  with wsum_mono[OF assms(1) le j q] DSum show ?thesis by simp
next
  case (DTot x R E)
  with v obtain q where q: "wtot num B x R E \<pi> j = Some q" and "v = nv q" by auto
  with wtot_mono[OF assms(1) le j q] DTot show ?thesis by simp
next
  case (DCnt R E)
  with v show ?thesis by (simp add: wcnt_data_indep[OF le j])
next
  case (DRecent E k)
  with v show ?thesis by (simp add: occurred_within_data_le[OF le j])
next
  case (DRunning E k)
  with v show ?thesis by (simp add: phase_data_indep[OF le j])
next
  case (DOver E k)
  with v show ?thesis by (simp add: phase_data_indep[OF le j])
next
  case (DSince E R k)
  with v show ?thesis by (simp add: since_data_indep[OF le j])
next
  case (DPast x k)
  with v obtain w t where w: "B \<pi> j x = Some w" and t: "T w = Some t" and vv: "v = bv (t + k < time \<pi> j)"
    by (auto split: Option.bind_splits)
  have "B \<pi> j \<sqsubseteq> B \<pi>' j" by (rule dmonoD[OF assms(1) le j])
  moreover have "x \<in> dom (B \<pi> j)" using w by (simp add: domI)
  ultimately have "B \<pi>' j x = B \<pi> j x" by (simp add: info_le_def)
  with w have "B \<pi>' j x = Some w" by simp
  with t vv DPast show ?thesis by (simp add: data_le_time[OF le j])
qed

lemma dread_append:
  assumes "causal B" and "j < length \<pi>"
  shows "dread num T nv bv \<Delta> B (\<pi> @ \<rho>) j = dread num T nv bv \<Delta> B \<pi> j"
  by (rule ext) (simp add: dread_def dval_causal[OF assms] causalD[OF assms] split: option.splits)

theorem dread_causal:
  assumes "causal B"
  shows "causal (dread num T nv bv \<Delta> B)"
  unfolding causal_def by (intro allI impI) (rule dread_append[OF assms])

lemma dread_le:
  assumes "dmono B" and le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
  shows "dread num T nv bv \<Delta> B \<pi> j \<sqsubseteq> dread num T nv bv \<Delta> B \<pi>' j"
  unfolding info_le_def
proof
  fix x assume x: "x \<in> dom (dread num T nv bv \<Delta> B \<pi> j)"
  show "dread num T nv bv \<Delta> B \<pi>' j x = dread num T nv bv \<Delta> B \<pi> j x"
  proof (cases "\<Delta> x")
    case None
    with x have "x \<in> dom (B \<pi> j)" by (simp add: dread_def dom_def)
    moreover have "B \<pi> j \<sqsubseteq> B \<pi>' j" by (rule dmonoD[OF assms(1) le j])
    ultimately have "B \<pi>' j x = B \<pi> j x" by (simp add: info_le_def)
    with None show ?thesis by (simp add: dread_def)
  next
    case (Some d)
    with x obtain v where v: "dval num T nv bv B d \<pi> j = Some v" by (auto simp: dread_def dom_def)
    from dval_dmono[OF assms(1) le j v] v Some show ?thesis by (simp add: dread_def)
  qed
qed

theorem dread_dmono:
  assumes "dmono B"
  shows "dmono (dread num T nv bv \<Delta> B)"
  unfolding dmono_def by (intro allI impI) (rule dread_le[OF assms])

text \<open>A count, an event at most \<open>k\<close> ago and the phases of a window always have a value.\<close>

theorem count_always_defined: "\<Delta> y = Some (DCnt R E) \<Longrightarrow> dread num T nv bv \<Delta> B \<pi> j y \<noteq> None"
  by (simp add: dread_def)

theorem phase_always_defined:
  "\<Delta> y = Some (DRunning E k) \<or> \<Delta> y = Some (DOver E k) \<or> \<Delta> y = Some (DRecent E k)
     \<Longrightarrow> dread num T nv bv \<Delta> B \<pi> j y \<noteq> None"
  by (auto simp: dread_def)

theorem since_always_defined: "\<Delta> y = Some (DSince E R k) \<Longrightarrow> dread num T nv bv \<Delta> B \<pi> j y \<noteq> None"
  by (simp add: dread_def)

end
