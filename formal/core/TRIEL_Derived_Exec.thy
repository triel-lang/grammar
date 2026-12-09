(*  Title:      TRIEL_Derived_Exec.thy
    Purpose:    The evaluator with derived factors: what TRIEL_Exec receives in version 2.6.
                (1) The evaluator with a reading of the trace, run_r T: evaluate_trace,
                    evaluate and run of TRIEL_Exec with a transformation T of the trace in
                    the place of btrace; run_final and run_data_mono for every T that keeps
                    the length, the times and the events and is causal, respectively
                    monotone; the evaluator of the core is the case T = btrace.
                (2) run_d: the reading that removes stale factors and then gives every
                    derived name its computed value; its finality, monotonicity,
                    conservativity and noninterference; a stale summand; a derived name over
                    a hidden factor, in a deadline; the reset of a window; the types of the
                    computed values.
                (3) The theorem on a limit: for a prohibition s MUST_NOT a WHEN l < y, with y
                    the total with the candidate over a sliding window, an accepted report
                    without a decision to block bounds the amounts of every interval of the
                    length of the window.
                (4) run_e: the evaluator removes what is sent under the derived names; all
                    of the above for run_e.
                (5) The table of first order, the evaluator run_xe, and the export to Haskell.
    Decisions:  A derived name is not declared as a factor and is not a hidden factor: the
                evaluator itself removes what a host sends under the names of the table.
                A window counts an action by the time of its entry in the trace, the time of
                its execution.
    SPDX-License-Identifier: Apache-2.0 OR BSD-3-Clause
*)

theory TRIEL_Derived_Exec
  imports TRIEL_Exec TRIEL_Derived
begin

section \<open>The evaluator with a reading of the trace\<close>

text \<open>A reading of the evaluator: from the factor declarations and the raw trace to the trace on
  which the verdicts are computed. The order is that of the core: first the hidden factors are
  removed (\<open>erase_obs\<close>), then the data are flattened (\<open>raw_trace\<close>), then the reading is
  applied.\<close>

type_synonym treading = "fdecl list \<Rightarrow> ctrace \<Rightarrow> ctrace"

text \<open>\<open>evaluate_trace\<close> of TRIEL_Exec with \<open>\<pi> = T fs (raw_trace obs)\<close> in place of
  \<open>\<pi> = btrace (max_age fs) (raw_trace obs)\<close>; nothing else is changed. The types are checked
  on the data as given, as in the core.\<close>

definition evaluate_trace_r :: "treading \<Rightarrow> spec \<Rightarrow> observation list \<Rightarrow> line list" where
  "evaluate_trace_r T sp obs =
     (case sp of Spec fs blk invs \<Rightarrow>
        (let \<pi> = T fs (raw_trace obs); \<tau>\<^sub>0 = time \<pi> 0; \<sigma>\<^sub>0 = st \<pi> 0 in
         if obs = [] \<or> \<not> activates time_of \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<or> \<not> inv_activates time_of \<tau>\<^sub>0 \<sigma>\<^sub>0 (map snd invs)
            \<or> \<not> else_order_ok time_of \<tau>\<^sub>0 \<sigma>\<^sub>0 blk
         then [LActivation False]
         else LActivation True #
           (if \<not> wf_block blk \<or> \<not> cont_free_prohibitions blk \<or> \<not> else_handlers_ok blk \<or> \<not> refs_ok blk
            then [LBlock False]
            else LBlock True #
              (case ill_typed fs obs of
                 Some e \<Rightarrow> [LTypes (Some e)]
               | None \<Rightarrow> LTypes None # map (term_line \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi>) [0..<length blk]
                          @ map (\<lambda>(n, \<iota>). LInvariant n (sinv_eval time_of \<iota> \<pi>)) invs
                          @ monitor_lines blk \<pi>))))"

definition evaluate_r :: "treading \<Rightarrow> spec \<Rightarrow> observation list \<Rightarrow> line list" where
  "evaluate_r T sp obs = (case time_order obs of Some j \<Rightarrow> [LTimeOrder j] | None \<Rightarrow> evaluate_trace_r T sp obs)"

definition run_r :: "treading \<Rightarrow> spec \<Rightarrow> observation list \<Rightarrow> line list" where
  "run_r T sp obs = (case sp of Spec fs blk invs \<Rightarrow> evaluate_r T sp (erase_obs (hidden fs) obs))"

text \<open>The evaluator of the core is the instance with the blocked trace.\<close>

theorem run_r_btrace: "run_r (\<lambda>fs. btrace (max_age fs)) = run"
proof (intro ext)
  fix sp obs
  obtain fs blk invs where sp: "sp = Spec fs blk invs" by (cases sp)
  have "evaluate_trace_r (\<lambda>fs. btrace (max_age fs)) sp ob = evaluate_trace sp ob" for ob
    by (simp add: sp evaluate_trace_r_def evaluate_trace_def)
  then show "run_r (\<lambda>fs. btrace (max_age fs)) sp obs = run sp obs"
    by (simp add: sp run_r_def run_def evaluate_r_def evaluate_def split: option.split)
qed

section \<open>The conditions on a reading\<close>

text \<open>Three conditions, each for every list of factor declarations.
  \<^item> \<open>keeps T\<close>: the reading keeps the length of the trace, and the time and the event of
    every entry; it changes only the states.
  \<^item> \<open>tcausal T\<close>: the reading of a longer trace begins with the reading of the shorter one,
    as \<open>btrace_prefix\<close> states for the blocked trace.
  \<^item> \<open>tmono T\<close>: more data in the trace gives more data in its reading, as
    \<open>btrace_data_le\<close> states for the blocked trace.\<close>

definition keeps :: "treading \<Rightarrow> bool" where
  "keeps T \<longleftrightarrow> (\<forall>fs \<pi>. length (T fs \<pi>) = length \<pi>
      \<and> (\<forall>j < length \<pi>. time (T fs \<pi>) j = time \<pi> j \<and> evt (T fs \<pi> ! j) = evt (\<pi> ! j)))"

definition tcausal :: "treading \<Rightarrow> bool" where
  "tcausal T \<longleftrightarrow> (\<forall>fs \<pi> \<rho>. take (length \<pi>) (T fs (\<pi> @ \<rho>)) = T fs \<pi>)"

definition tmono :: "treading \<Rightarrow> bool" where
  "tmono T \<longleftrightarrow> (\<forall>fs \<pi> \<pi>'. data_le \<pi> \<pi>' \<longrightarrow> data_le (T fs \<pi>) (T fs \<pi>'))"

lemma keeps_length: "keeps T \<Longrightarrow> length (T fs \<pi>) = length \<pi>"
  by (simp add: keeps_def)

lemma keeps_time: "keeps T \<Longrightarrow> j < length \<pi> \<Longrightarrow> time (T fs \<pi>) j = time \<pi> j"
  by (simp add: keeps_def)

lemma keeps_evt: "keeps T \<Longrightarrow> j < length \<pi> \<Longrightarrow> evt (T fs \<pi> ! j) = evt (\<pi> ! j)"
  by (simp add: keeps_def)

lemma tcausalD: "tcausal T \<Longrightarrow> take (length \<pi>) (T fs (\<pi> @ \<rho>)) = T fs \<pi>"
  by (simp add: tcausal_def)

lemma tmonoD: "tmono T \<Longrightarrow> data_le \<pi> \<pi>' \<Longrightarrow> data_le (T fs \<pi>) (T fs \<pi>')"
  by (simp add: tmono_def)

text \<open>A reading that keeps the times of a trace gives a trace.\<close>

lemma keeps_is_trace:
  assumes K: "keeps T" and tr: "is_trace \<pi>"
  shows "is_trace (T fs \<pi>)"
proof -
  have "map tstamp (T fs \<pi>) = map tstamp \<pi>"
  proof (rule nth_equalityI)
    show "length (map tstamp (T fs \<pi>)) = length (map tstamp \<pi>)" by (simp add: keeps_length[OF K])
  next
    fix j assume "j < length (map tstamp (T fs \<pi>))"
    then have j: "j < length \<pi>" by (simp add: keeps_length[OF K])
    have "time (T fs \<pi>) j = time \<pi> j" by (rule keeps_time[OF K j])
    with j show "map tstamp (T fs \<pi>) ! j = map tstamp \<pi> ! j"
      by (simp add: keeps_length[OF K] time_def)
  qed
  moreover have "T fs \<pi> \<noteq> []"
  proof
    assume "T fs \<pi> = []"
    then have "length \<pi> = 0" using keeps_length[OF K, of fs \<pi>] by simp
    with tr show False by (simp add: is_trace_def)
  qed
  ultimately show ?thesis using tr by (simp add: is_trace_def)
qed

text \<open>A causal reading extends its own result when the trace is extended.\<close>

lemma tcausal_append:
  assumes "tcausal T"
  shows "\<exists>\<rho>'. T fs (\<pi> @ \<rho>) = T fs \<pi> @ \<rho>'"
proof -
  have "take (length \<pi>) (T fs (\<pi> @ \<rho>)) = T fs \<pi>" by (rule tcausalD[OF assms])
  then have "T fs (\<pi> @ \<rho>) = T fs \<pi> @ drop (length \<pi>) (T fs (\<pi> @ \<rho>))"
    by (metis append_take_drop_id)
  then show ?thesis by blast
qed

text \<open>The blocked trace of the core satisfies the three conditions.\<close>

lemma btrace_keeps: "keeps (\<lambda>fs. btrace (max_age fs))"
  by (simp add: keeps_def btrace_time btrace_evt)

lemma btrace_tcausal: "tcausal (\<lambda>fs. btrace (max_age fs))"
  by (simp add: tcausal_def btrace_prefix)

lemma btrace_tmono: "tmono (\<lambda>fs. btrace (max_age fs))"
  by (simp add: tmono_def btrace_data_le)

section \<open>Noninterference\<close>

text \<open>The hidden factors are removed before the reading is applied, so the report does not
  depend on their values, whatever the reading (the shape of \<open>run_noninterference\<close>).\<close>

theorem run_r_noninterference:
  assumes "erase_obs (hidden fs) obs = erase_obs (hidden fs) obs'"
  shows "run_r T (Spec fs blk invs) obs = run_r T (Spec fs blk invs) obs'"
  using assms by (simp add: run_r_def)

corollary run_r_erase:
  "run_r T (Spec fs blk invs) (erase_obs (hidden fs) obs) = run_r T (Spec fs blk invs) obs"
  by (rule run_r_noninterference) (simp add: erase_obs_idem)

section \<open>The shape of an accepted report\<close>

text \<open>A report with the line \<open>LTypes None\<close> passed every check: the order of the times, the
  activation, the block and the types. It then consists of the three lines of the checks and
  the lines computed on the reading of the trace.\<close>

lemma run_r_accepted:
  assumes ok: "LTypes None \<in> set (run_r T (Spec fs blk invs) obs)"
  defines "\<pi> \<equiv> T fs (raw_trace (erase_obs (hidden fs) obs))"
  shows "time_order (erase_obs (hidden fs) obs) = None" and "obs \<noteq> []"
    and "ill_typed fs (erase_obs (hidden fs) obs) = None"
    and "activates time_of (time \<pi> 0) (st \<pi> 0) blk"
    and "run_r T (Spec fs blk invs) obs = LActivation True # LBlock True # LTypes None #
           (map (term_line (time \<pi> 0) (st \<pi> 0) blk \<pi>) [0..<length blk]
            @ map (\<lambda>(n, \<iota>). LInvariant n (sinv_eval time_of \<iota> \<pi>)) invs
            @ monitor_lines blk \<pi>)"
proof -
  let ?O = "erase_obs (hidden fs) obs"
  have run: "run_r T (Spec fs blk invs) obs = evaluate_r T (Spec fs blk invs) ?O"
    by (simp add: run_r_def)
  show to: "time_order ?O = None"
  proof (rule ccontr)
    assume "time_order ?O \<noteq> None"
    then obtain j where "time_order ?O = Some j" by blast
    then have "run_r T (Spec fs blk invs) obs = [LTimeOrder j]" by (simp add: run evaluate_r_def)
    with ok show False by simp
  qed
  have ev: "run_r T (Spec fs blk invs) obs = evaluate_trace_r T (Spec fs blk invs) ?O"
    using to by (simp add: run evaluate_r_def)
  show ne: "obs \<noteq> []"
  proof
    assume "obs = []"
    then have "run_r T (Spec fs blk invs) obs = [LActivation False]"
      by (simp add: run_r_def evaluate_r_def time_order_def evaluate_trace_r_def erase_obs_def)
    with ok show False by simp
  qed
  then have neO: "?O \<noteq> []" by (simp add: erase_obs_def)
  let ?act = "activates time_of (time \<pi> 0) (st \<pi> 0) blk
              \<and> inv_activates time_of (time \<pi> 0) (st \<pi> 0) (map snd invs)
              \<and> else_order_ok time_of (time \<pi> 0) (st \<pi> 0) blk"
  let ?blk = "wf_block blk \<and> cont_free_prohibitions blk \<and> else_handlers_ok blk \<and> refs_ok blk"
  let ?lines = "map (term_line (time \<pi> 0) (st \<pi> 0) blk \<pi>) [0..<length blk]
                @ map (\<lambda>(n, \<iota>). LInvariant n (sinv_eval time_of \<iota> \<pi>)) invs
                @ monitor_lines blk \<pi>"
  have E: "evaluate_trace_r T (Spec fs blk invs) ?O =
             (if \<not> ?act then [LActivation False]
              else LActivation True # (if \<not> ?blk then [LBlock False] else LBlock True #
                (case ill_typed fs ?O of Some e \<Rightarrow> [LTypes (Some e)]
                 | None \<Rightarrow> LTypes None # ?lines)))"
    using neO by (simp add: evaluate_trace_r_def Let_def flip: \<pi>_def)
  have all: "?act \<and> ?blk \<and> ill_typed fs ?O = None"
    using ok unfolding ev E by (auto split: if_splits option.splits)
  then show "ill_typed fs ?O = None" and "activates time_of (time \<pi> 0) (st \<pi> 0) blk" by blast+
  from all show "run_r T (Spec fs blk invs) obs = LActivation True # LBlock True # LTypes None # ?lines"
    unfolding ev E by simp
qed

section \<open>Verdicts are final in the report\<close>

text \<open>\<open>run_final\<close> of TRIEL_Exec for the evaluator with a reading: for every reading that keeps
  the length and the times of the trace and is causal, a decided line of the report stays the
  same when observations are appended (for a composite line its status, for a monitor line
  its decisions, which are extended and not revised: \<open>same_verdict\<close>), unless the longer list
  is rejected for its time order or for the types of its data. The statement is that of
  \<open>run_final\<close> with \<open>run_r T\<close> in place of \<open>run\<close>, and the proof is its proof: the theorems of
  finality of the core are about arbitrary traces, and the proof of \<open>run_final\<close> uses of the
  blocked trace only that it is a trace (\<open>btrace_is_trace\<close>), that it is not empty, and that
  the blocked trace of the longer list begins with that of the shorter one
  (\<open>btrace_append\<close>).\<close>

theorem run_r_final:
  assumes K: "keeps T" and C: "tcausal T"
    and i: "i < length (run_r T sp obs)" and dec: "decided (run_r T sp obs ! i)"
  shows "same_verdict (run_r T sp obs ! i) (run_r T sp (obs @ more) ! i)
         \<or> (\<exists>j. run_r T sp (obs @ more) = [LTimeOrder j])
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_r T sp (obs @ more)))"
proof -
  obtain fs blk invs where sp: "sp = Spec fs blk invs" by (cases sp)
  let ?H = "hidden fs"
  let ?O = "erase_obs ?H obs" and ?O' = "erase_obs ?H (obs @ more)"
  have O': "?O' = ?O @ erase_obs ?H more" by (simp add: erase_obs_def)
  have run: "run_r T sp obs = evaluate_r T sp ?O" "run_r T sp (obs @ more) = evaluate_r T sp ?O'"
    by (simp_all add: run_r_def sp)
  show ?thesis
  proof (cases "time_order ?O'")
    case (Some j)
    then show ?thesis by (simp add: run evaluate_r_def)
  next
    case None
    note None' = None
    have to: "time_order ?O = None"
    proof (rule ccontr)
      assume "time_order ?O \<noteq> None"
      then obtain j where "time_order ?O = Some j" by blast
      then have "run_r T sp obs = [LTimeOrder j]" by (simp add: run evaluate_r_def)
      with i dec show False by simp
    qed
    define \<pi> where "\<pi> = T fs (raw_trace ?O)"
    define \<pi>' where "\<pi>' = T fs (raw_trace ?O')"
    have ne: "obs \<noteq> []"
    proof
      assume "obs = []"
      then have "run_r T sp obs = [LActivation False]"
        by (simp add: run_r_def evaluate_r_def time_order_def evaluate_trace_r_def sp erase_obs_def)
      with i dec show False by simp
    qed
    then have neO: "?O \<noteq> []" and neO': "?O' \<noteq> []" by (simp_all add: erase_obs_def)
    have rt: "raw_trace ?O' = raw_trace ?O @ raw_trace (erase_obs ?H more)"
      unfolding O' by (simp add: raw_trace_def)
    obtain \<rho> where pr: "\<pi>' = \<pi> @ \<rho>"
      using tcausal_append[OF C, of fs "raw_trace ?O" "raw_trace (erase_obs ?H more)"]
      unfolding \<pi>_def \<pi>'_def rt by blast
    have tr': "is_trace \<pi>'"
      unfolding \<pi>'_def by (rule keeps_is_trace[OF K]) (use None neO' time_order_is_trace in blast)
    have lp: "0 < length \<pi>" using ne by (simp add: \<pi>_def keeps_length[OF K] length_raw_trace)
    then have nep: "\<pi> \<noteq> []" by auto
    have t0: "time \<pi>' 0 = time \<pi> 0" and s0: "st \<pi>' 0 = st \<pi> 0"
      using lp pr by simp_all
    have ev: "evaluate_r T sp ?O = evaluate_trace_r T sp ?O" "evaluate_r T sp ?O' = evaluate_trace_r T sp ?O'"
      using to None by (simp_all add: evaluate_r_def)
    let ?act = "activates time_of (time \<pi> 0) (st \<pi> 0) blk
                \<and> inv_activates time_of (time \<pi> 0) (st \<pi> 0) (map snd invs)
                \<and> else_order_ok time_of (time \<pi> 0) (st \<pi> 0) blk"
    let ?blk = "wf_block blk \<and> cont_free_prohibitions blk \<and> else_handlers_ok blk \<and> refs_ok blk"
    let ?lines = "\<lambda>p. map (term_line (time \<pi> 0) (st \<pi> 0) blk p) [0..<length blk]
                     @ map (\<lambda>(n, \<iota>). LInvariant n (sinv_eval time_of \<iota> p)) invs
                     @ monitor_lines blk p"
    have E: "evaluate_trace_r T sp ?O =
               (if \<not> ?act then [LActivation False]
                else LActivation True # (if \<not> ?blk then [LBlock False] else LBlock True #
                  (case ill_typed fs ?O of Some e \<Rightarrow> [LTypes (Some e)]
                   | None \<Rightarrow> LTypes None # ?lines \<pi>)))"
      using neO by (simp add: evaluate_trace_r_def sp Let_def flip: \<pi>_def)
    have E': "evaluate_trace_r T sp ?O' =
               (if \<not> ?act then [LActivation False]
                else LActivation True # (if \<not> ?blk then [LBlock False] else LBlock True #
                  (case ill_typed fs ?O' of Some e \<Rightarrow> [LTypes (Some e)]
                   | None \<Rightarrow> LTypes None # ?lines \<pi>')))"
      using neO' by (simp add: evaluate_trace_r_def sp Let_def t0 s0 flip: \<pi>'_def
                         split: option.split)
    have act: "?act" and blk: "?blk" and ty: "ill_typed fs ?O = None"
      using i dec unfolding run ev E by (auto split: if_splits option.splits simp: nth_Cons')
    then have R: "run_r T sp obs = LActivation True # LBlock True # LTypes None # ?lines \<pi>"
      unfolding run ev E by simp
    show ?thesis
    proof (cases "ill_typed fs ?O'")
      case (Some e)
      with act blk have "LTypes (Some e) \<in> set (run_r T sp (obs @ more))"
        unfolding run ev E' by simp
      then show ?thesis by blast
    next
      case None
      with act blk have R': "run_r T sp (obs @ more) = LActivation True # LBlock True # LTypes None # ?lines \<pi>'"
        unfolding run ev E' by simp
      have "3 \<le> i" using i dec unfolding R by (cases i; cases "i - 1"; cases "i - 2") auto
      define k where "k = i - 3"
      with \<open>3 \<le> i\<close> have k: "i = Suc (Suc (Suc k))" by arith
      have kl: "k < length (?lines \<pi>)" using i unfolding R k by simp
      have dk: "decided (?lines \<pi> ! k)" using dec unfolding R k by simp
      have "same_verdict (?lines \<pi> ! k) (?lines \<pi>' ! k)"
      proof (cases "k < length blk")
        case True
        have "decided (term_line (time \<pi> 0) (st \<pi> 0) blk \<pi> k)" using dk True by (simp add: nth_append)
        from term_line_final[OF tr'[unfolded pr] nep this] True show ?thesis
          by (simp add: nth_append pr)
      next
        case False
        define n where "n = k - length blk"
        let ?rest = "\<lambda>p. map (\<lambda>(n, \<iota>). LInvariant n (sinv_eval time_of \<iota> p)) invs @ monitor_lines blk p"
        have kn: "?lines p ! k = ?rest p ! n" for p
          using False by (simp add: nth_append n_def)
        have nl: "n < length invs + length (prohibitions blk)"
          using kl False by (simp add: n_def monitor_lines_def)
        show ?thesis
        proof (cases "n < length invs")
          case True
          obtain nm \<iota> where inv: "invs ! n = (nm, \<iota>)" by (cases "invs ! n")
          have l: "?lines p ! k = LInvariant nm (sinv_eval time_of \<iota> p)" for p
            unfolding kn using True inv by (simp add: nth_append)
          from dk obtain b where b: "sinv_eval time_of \<iota> \<pi> = Some b" by (auto simp: l)
          from sinv_final[OF tr'[unfolded pr] nep b] show ?thesis by (simp add: l pr b same_verdict_refl)
        next
          case False
          define m where "m = n - length invs"
          have ml: "m < length (prohibitions blk)" using nl False unfolding m_def by arith
          have l: "?lines p ! k = monitor_line blk p (prohibitions blk ! m)" for p
            unfolding kn using False ml by (simp add: nth_append monitor_lines_def m_def)
          have "prohibitions blk ! m \<in> set (prohibitions blk)" using ml by (rule nth_mem)
          from monitor_line_final[OF this] show ?thesis by (simp add: l pr)
        qed
      qed
      then show ?thesis unfolding R R' k by simp
    qed
  qed
qed

section \<open>Verdicts survive more data in the report\<close>

text \<open>\<open>run_data_mono\<close> of TRIEL_Exec for the evaluator with a reading: for every reading that
  keeps the length and the times of the trace and is monotone in the data, and for a
  specification in which the conditions of prohibitions and permissions and the formulas of
  invariants are without PRESENT and DEFAULT, if the observations \<open>obs\<close> were accepted, then
  either \<open>obs'\<close>, the same observations with more data, is rejected for the types of its data,
  or the report on \<open>obs'\<close> has the same number of lines and every line of it refines the
  corresponding line of the report on \<open>obs\<close>. The statement is that of \<open>run_data_mono\<close> with
  \<open>run_r T\<close> in place of \<open>run\<close>. Activation on more data succeeds with the same deadlines
  because the state of entry 0 of the reading carries more data (\<open>activates_mono\<close>,
  \<open>inv_activates_mono\<close>, \<open>else_order_ok_mono\<close>, all from \<open>resolve_mono\<close>).\<close>

theorem run_r_data_mono:
  assumes K: "keeps T" and Mo: "tmono T"
    and pf: "present_free_spec sp" and le: "obs_le obs obs'"
    and ok: "LTypes None \<in> set (run_r T sp obs)" and i: "i < length (run_r T sp obs)"
  shows "(length (run_r T sp obs') = length (run_r T sp obs) \<and> line_refines (run_r T sp obs ! i) (run_r T sp obs' ! i))
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_r T sp obs'))"
proof -
  obtain fs blk invs where sp: "sp = Spec fs blk invs" by (cases sp)
  let ?H = "hidden fs"
  let ?O = "erase_obs ?H obs" and ?O' = "erase_obs ?H obs'"
  have leO: "obs_le ?O ?O'" by (rule erase_obs_le[OF le])
  have run: "run_r T sp obs = evaluate_r T sp ?O" "run_r T sp obs' = evaluate_r T sp ?O'"
    by (simp_all add: run_r_def sp)
  have to': "time_order ?O' = time_order ?O" by (rule time_order_obs_le[OF leO])
  have to: "time_order ?O = None"
  proof (rule ccontr)
    assume "time_order ?O \<noteq> None"
    then obtain j where "time_order ?O = Some j" by blast
    then have "run_r T sp obs = [LTimeOrder j]" by (simp add: run evaluate_r_def)
    with ok show False by simp
  qed
  define \<pi> where "\<pi> = T fs (raw_trace ?O)"
  define \<pi>' where "\<pi>' = T fs (raw_trace ?O')"
  have ne: "obs \<noteq> []"
  proof
    assume "obs = []"
    then have "run_r T sp obs = [LActivation False]"
      by (simp add: run_r_def evaluate_r_def time_order_def evaluate_trace_r_def sp erase_obs_def)
    with ok show False by simp
  qed
  then have neO: "?O \<noteq> []" by (simp add: erase_obs_def)
  have lO: "length ?O' = length ?O" using leO by (simp add: obs_le_def)
  have neO': "?O' \<noteq> []" using lO neO length_0_conv by metis
  have lp: "data_le \<pi> \<pi>'"
    unfolding \<pi>_def \<pi>'_def by (rule tmonoD[OF Mo raw_trace_data_le[OF leO]])
  have tr: "is_trace \<pi>"
    unfolding \<pi>_def by (rule keeps_is_trace[OF K]) (use to neO time_order_is_trace in blast)
  have lp0: "0 < length \<pi>" using ne by (simp add: \<pi>_def keeps_length[OF K] length_raw_trace)
  then have nep: "\<pi> \<noteq> []" by auto
  have t0: "time \<pi>' 0 = time \<pi> 0" by (rule data_le_time[OF lp lp0])
  have s0: "st \<pi> 0 \<sqsubseteq> st \<pi>' 0" by (rule data_le_st[OF lp lp0])
  have ev: "evaluate_r T sp ?O = evaluate_trace_r T sp ?O" "evaluate_r T sp ?O' = evaluate_trace_r T sp ?O'"
    using to to' by (simp_all add: evaluate_r_def)
  let ?act = "\<lambda>\<sigma>. activates time_of (time \<pi> 0) \<sigma> blk
                \<and> inv_activates time_of (time \<pi> 0) \<sigma> (map snd invs)
                \<and> else_order_ok time_of (time \<pi> 0) \<sigma> blk"
  let ?blk = "wf_block blk \<and> cont_free_prohibitions blk \<and> else_handlers_ok blk \<and> refs_ok blk"
  let ?lines = "\<lambda>\<sigma> p. map (term_line (time \<pi> 0) \<sigma> blk p) [0..<length blk]
                     @ map (\<lambda>(n, \<iota>). LInvariant n (sinv_eval time_of \<iota> p)) invs
                     @ monitor_lines blk p"
  have E: "evaluate_trace_r T sp ?O =
             (if \<not> ?act (st \<pi> 0) then [LActivation False]
              else LActivation True # (if \<not> ?blk then [LBlock False] else LBlock True #
                (case ill_typed fs ?O of Some e \<Rightarrow> [LTypes (Some e)]
                 | None \<Rightarrow> LTypes None # ?lines (st \<pi> 0) \<pi>)))"
    using neO by (simp add: evaluate_trace_r_def sp Let_def flip: \<pi>_def)
  have E': "evaluate_trace_r T sp ?O' =
             (if \<not> ?act (st \<pi>' 0) then [LActivation False]
              else LActivation True # (if \<not> ?blk then [LBlock False] else LBlock True #
                (case ill_typed fs ?O' of Some e \<Rightarrow> [LTypes (Some e)]
                 | None \<Rightarrow> LTypes None # ?lines (st \<pi>' 0) \<pi>')))"
    using neO' by (simp add: evaluate_trace_r_def sp Let_def t0 flip: \<pi>'_def
                       split: option.split)
  have act: "?act (st \<pi> 0)" and blk: "?blk" and ty: "ill_typed fs ?O = None"
    using ok unfolding run ev E by (auto split: if_splits option.splits)
  have act': "?act (st \<pi>' 0)"
    using act activates_mono[OF s0] inv_activates_mono[OF s0] else_order_ok_mono[OF s0] by blast
  have R: "run_r T sp obs = LActivation True # LBlock True # LTypes None # ?lines (st \<pi> 0) \<pi>"
    unfolding run ev E using act blk ty by simp
  show ?thesis
  proof (cases "ill_typed fs ?O'")
    case (Some e)
    with act' blk have "LTypes (Some e) \<in> set (run_r T sp obs')" unfolding run ev E' by simp
    then show ?thesis by blast
  next
    case None
    with act' blk have R': "run_r T sp obs' = LActivation True # LBlock True # LTypes None # ?lines (st \<pi>' 0) \<pi>'"
      unfolding run ev E' by simp
    have len: "length (run_r T sp obs') = length (run_r T sp obs)"
      unfolding R R' by (simp add: monitor_lines_def)
    have "line_refines (run_r T sp obs ! i) (run_r T sp obs' ! i)"
    proof (cases "3 \<le> i")
      case False
      then have "i = 0 \<or> i = Suc 0 \<or> i = Suc (Suc 0)" by presburger
      then show ?thesis unfolding R R' by (auto simp: line_refines_refl)
    next
      case True
      define k where "k = i - 3"
      with True have k: "i = Suc (Suc (Suc k))" by arith
      have kl: "k < length (?lines (st \<pi> 0) \<pi>)" using i unfolding R k by simp
      have act0: "activates time_of (time \<pi> 0) (st \<pi> 0) blk" using act by blast
      have "line_refines (?lines (st \<pi> 0) \<pi> ! k) (?lines (st \<pi>' 0) \<pi>' ! k)"
      proof (cases "k < length blk")
        case True
        from pf have "\<forall>t \<in> set blk. norm_present_free t" by (simp add: sp)
        from bspec[OF this nth_mem[OF True]] have npf: "norm_present_free (blk ! k)" .
        from term_line_data_mono[OF act0 s0 tr lp True npf] True show ?thesis
          by (simp add: nth_append)
      next
        case False
        define n where "n = k - length blk"
        let ?rest = "\<lambda>p. map (\<lambda>(n, \<iota>). LInvariant n (sinv_eval time_of \<iota> p)) invs @ monitor_lines blk p"
        have kn: "?lines \<sigma> p ! k = ?rest p ! n" for \<sigma> p
          using False by (simp add: nth_append n_def)
        have nl: "n < length invs + length (prohibitions blk)"
          using kl False by (simp add: n_def monitor_lines_def)
        show ?thesis
        proof (cases "n < length invs")
          case True
          obtain nm \<iota> where inv: "invs ! n = (nm, \<iota>)" by (cases "invs ! n")
          have l: "?lines \<sigma> p ! k = LInvariant nm (sinv_eval time_of \<iota> p)" for \<sigma> p
            unfolding kn using True inv by (simp add: nth_append)
          from pf have "\<forall>x \<in> set invs. present_free (sinv_formula (snd x))" by (simp add: sp)
          from bspec[OF this nth_mem[OF True]] inv have pfi: "present_free (sinv_formula \<iota>)" by simp
          show ?thesis
          proof (cases "sinv_eval time_of \<iota> \<pi>")
            case None
            then show ?thesis by (simp add: l)
          next
            case (Some b)
            from sinv_data_mono_le[OF pfi nep lp Some] Some show ?thesis by (simp add: l)
          qed
        next
          case False
          define m where "m = n - length invs"
          have ml: "m < length (prohibitions blk)" using nl False unfolding m_def by arith
          have l: "?lines \<sigma> p ! k = monitor_line blk p (prohibitions blk ! m)" for \<sigma> p
            unfolding kn using False ml by (simp add: nth_append monitor_lines_def m_def)
          have "prohibitions blk ! m \<in> set (prohibitions blk)" using ml by (rule nth_mem)
          then have "prohibitions blk ! m < length blk" by (simp add: prohibitions_def)
          from pf have "\<forall>t \<in> set blk. norm_present_free t" by (simp add: sp)
          from bspec[OF this nth_mem[OF \<open>prohibitions blk ! m < length blk\<close>]]
          have "norm_present_free (blk ! (prohibitions blk ! m))" .
          from monitor_line_data_mono[OF lp this] show ?thesis by (simp add: l)
        qed
      qed
      then show ?thesis unfolding R R' k by simp
    qed
    with len show ?thesis by blast
  qed
qed

text \<open>Activation alone, on the same observations with more data: an activated report stays
  activated, for every monotone reading and every specification (PRESENT and DEFAULT in its
  conditions do not matter here: a deadline is not a condition). This is \<open>resolve_mono\<close> at the
  state of entry 0 of the reading.\<close>

theorem run_r_activation_mono:
  assumes K: "keeps T" and Mo: "tmono T" and le: "obs_le obs obs'"
    and act: "LActivation True \<in> set (run_r T sp obs)"
  shows "LActivation True \<in> set (run_r T sp obs')"
proof -
  obtain fs blk invs where sp: "sp = Spec fs blk invs" by (cases sp)
  let ?H = "hidden fs"
  let ?O = "erase_obs ?H obs" and ?O' = "erase_obs ?H obs'"
  have leO: "obs_le ?O ?O'" by (rule erase_obs_le[OF le])
  have run: "run_r T sp obs = evaluate_r T sp ?O" "run_r T sp obs' = evaluate_r T sp ?O'"
    by (simp_all add: run_r_def sp)
  have to': "time_order ?O' = time_order ?O" by (rule time_order_obs_le[OF leO])
  have to: "time_order ?O = None"
  proof (rule ccontr)
    assume "time_order ?O \<noteq> None"
    then obtain j where "time_order ?O = Some j" by blast
    then have "run_r T sp obs = [LTimeOrder j]" by (simp add: run evaluate_r_def)
    with act show False by simp
  qed
  define \<pi> where "\<pi> = T fs (raw_trace ?O)"
  define \<pi>' where "\<pi>' = T fs (raw_trace ?O')"
  have ne: "obs \<noteq> []"
  proof
    assume "obs = []"
    then have "run_r T sp obs = [LActivation False]"
      by (simp add: run_r_def evaluate_r_def time_order_def evaluate_trace_r_def sp erase_obs_def)
    with act show False by simp
  qed
  then have neO: "?O \<noteq> []" by (simp add: erase_obs_def)
  have lO: "length ?O' = length ?O" using leO by (simp add: obs_le_def)
  have neO': "?O' \<noteq> []" using lO neO length_0_conv by metis
  have lp: "data_le \<pi> \<pi>'"
    unfolding \<pi>_def \<pi>'_def by (rule tmonoD[OF Mo raw_trace_data_le[OF leO]])
  have lp0: "0 < length \<pi>" using ne by (simp add: \<pi>_def keeps_length[OF K] length_raw_trace)
  have t0: "time \<pi>' 0 = time \<pi> 0" by (rule data_le_time[OF lp lp0])
  have s0: "st \<pi> 0 \<sqsubseteq> st \<pi>' 0" by (rule data_le_st[OF lp lp0])
  have ev: "evaluate_r T sp ?O = evaluate_trace_r T sp ?O" "evaluate_r T sp ?O' = evaluate_trace_r T sp ?O'"
    using to to' by (simp_all add: evaluate_r_def)
  let ?act = "\<lambda>\<sigma>. activates time_of (time \<pi> 0) \<sigma> blk
                \<and> inv_activates time_of (time \<pi> 0) \<sigma> (map snd invs)
                \<and> else_order_ok time_of (time \<pi> 0) \<sigma> blk"
  have E: "?act (st \<pi> 0) \<or> evaluate_trace_r T sp ?O = [LActivation False]"
    using neO by (simp add: evaluate_trace_r_def sp Let_def flip: \<pi>_def)
  have E': "?act (st \<pi>' 0) \<Longrightarrow> LActivation True \<in> set (evaluate_trace_r T sp ?O')"
    using neO' by (simp add: evaluate_trace_r_def sp Let_def t0 flip: \<pi>'_def)
  have a: "?act (st \<pi> 0)" using act E unfolding run ev by auto
  have "?act (st \<pi>' 0)"
    using a activates_mono[OF s0] inv_activates_mono[OF s0] else_order_ok_mono[OF s0] by blast
  from E'[OF this] show ?thesis unfolding run ev .
qed

section \<open>The theorems of the core from the general ones\<close>

text \<open>The two theorems of the evaluator of the core, word for word, as instances of the general
  theorems at the blocked trace. They are already theorems of TRIEL_Exec; proving them again
  from \<open>run_r_final\<close> and \<open>run_r_data_mono\<close> checks that the general statements are not weaker
  than the ones they generalise.\<close>

corollary run_final_from_run_r:
  assumes i: "i < length (run sp obs)" and dec: "decided (run sp obs ! i)"
  shows "same_verdict (run sp obs ! i) (run sp (obs @ more) ! i)
         \<or> (\<exists>j. run sp (obs @ more) = [LTimeOrder j])
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run sp (obs @ more)))"
  using run_r_final[OF btrace_keeps btrace_tcausal, where sp = sp and obs = obs and i = i and more = more]
    i dec
  by (simp add: run_r_btrace)

corollary run_data_mono_from_run_r:
  assumes pf: "present_free_spec sp" and le: "obs_le obs obs'"
    and ok: "LTypes None \<in> set (run sp obs)" and i: "i < length (run sp obs)"
  shows "(length (run sp obs') = length (run sp obs) \<and> line_refines (run sp obs ! i) (run sp obs' ! i))
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run sp obs'))"
  using run_r_data_mono[OF btrace_keeps btrace_tmono pf le, where i = i] ok i
  by (simp add: run_r_btrace)

section \<open>The reading with derived factors\<close>

text \<open>The table of the derived names of a specification, at the types of the evaluator: a
  complex name is given one of the eight derived factors of TRIEL_Derived.\<close>

type_synonym dtable = "path \<Rightarrow> (path, name, act) dfactor option"

text \<open>The derived reading of the evaluator: numbers and times are read from the values of the
  core with \<open>num_of\<close> and \<open>time_of\<close>, and a computed number or truth value is the value \<open>ANum\<close> or
  \<open>ABool\<close> of the core. The summands are read in the recorded states of the trace it is
  applied to.\<close>

abbreviation dreadc :: "dtable \<Rightarrow> (path, atom, name, act) reading" where
  "dreadc \<Delta> \<equiv> dread num_of time_of ANum ABool \<Delta> raw"

text \<open>The reading of the trace: first the stale factors are removed, as in the core
  (\<open>btrace\<close>), then every derived name gets its value, computed from the states without stale
  factors.\<close>

definition dtr :: "dtable \<Rightarrow> treading" where
  "dtr \<Delta> fs \<pi> = dtrace (dreadc \<Delta>) (btrace (max_age fs) \<pi>)"

definition run_d :: "dtable \<Rightarrow> spec \<Rightarrow> observation list \<Rightarrow> line list" where
  "run_d \<Delta> = run_r (\<lambda>fs \<pi>. dtrace (dread num_of time_of ANum ABool \<Delta> raw) (btrace (max_age fs) \<pi>))"

lemma run_d_dtr: "run_d \<Delta> = run_r (dtr \<Delta>)"
  unfolding run_d_def by (rule arg_cong[where f = run_r]) (intro ext, simp add: dtr_def)

lemma dtr_length [simp]: "length (dtr \<Delta> fs \<pi>) = length \<pi>"
  by (simp add: dtr_def)

lemma dtr_st: "j < length \<pi> \<Longrightarrow> st (dtr \<Delta> fs \<pi>) j = dreadc \<Delta> (btrace (max_age fs) \<pi>) j"
  by (simp add: dtr_def)

lemma dtr_time: "j < length \<pi> \<Longrightarrow> time (dtr \<Delta> fs \<pi>) j = time \<pi> j"
  by (simp add: dtr_def btrace_time)

lemma dtr_evt: "j < length \<pi> \<Longrightarrow> evt (dtr \<Delta> fs \<pi> ! j) = evt (\<pi> ! j)"
  by (simp add: dtr_def btrace_evt)

text \<open>A name that is not derived has the value of the blocked state of the core; a derived
  name has its computed value.\<close>

lemma dtr_plain:
  "j < length \<pi> \<Longrightarrow> \<Delta> p = None \<Longrightarrow> st (dtr \<Delta> fs \<pi>) j p = blockp (max_age fs) \<pi> j p"
  by (simp add: dtr_st dread_def raw_def btrace_st)

lemma dtr_derived:
  "j < length \<pi> \<Longrightarrow> \<Delta> p = Some d \<Longrightarrow>
     st (dtr \<Delta> fs \<pi>) j p = dval num_of time_of ANum ABool raw d (btrace (max_age fs) \<pi>) j"
  by (simp add: dtr_st dread_def)

section \<open>The reading of the core is causal and monotone\<close>

text \<open>The blocked states of the evaluator, \<open>blockp\<close>, as a reading in the sense of
  TRIEL_Derived: its derived trace is the blocked trace, and it is causal and monotone. Both
  properties are the two lemmas of the core about the blocked trace, \<open>btrace_prefix\<close> and
  \<open>blockp_data_le\<close> (from which \<open>btrace_data_le\<close> is proved), read entry by entry.\<close>

lemma dtrace_blockp: "dtrace (blockp M) \<pi> = btrace M \<pi>"
  by (simp add: dtrace_def btrace_def)

theorem blockp_causal: "causal (blockp M :: ('f list, 'v, 's, 'a) reading)"
  unfolding causal_def
proof (intro allI impI)
  fix \<pi> \<rho> :: "('f list, 'v, 's, 'a) itrace" and j assume j: "j < length \<pi>"
  have "take (length \<pi>) (btrace M (\<pi> @ \<rho>)) ! j = btrace M \<pi> ! j" by (simp only: btrace_prefix)
  then have "btrace M (\<pi> @ \<rho>) ! j = btrace M \<pi> ! j" using j by simp
  then have "st (btrace M (\<pi> @ \<rho>)) j = st (btrace M \<pi>) j" by (simp add: st_def)
  then show "blockp M (\<pi> @ \<rho>) j = blockp M \<pi> j" using j by (simp add: btrace_st)
qed

theorem blockp_dmono: "dmono (blockp M :: ('f list, 'v, 's, 'a) reading)"
  unfolding dmono_def by (intro allI impI) (rule blockp_data_le)

text \<open>The blocked trace has the times and events of the trace and states with less data.\<close>

lemma btrace_le_raw: "data_le (btrace M \<pi>) \<pi>"
proof -
  have "tstamp (\<pi> ! j) = tstamp (btrace M \<pi> ! j) \<and> evt (\<pi> ! j) = evt (btrace M \<pi> ! j)
      \<and> st (btrace M \<pi>) j \<sqsubseteq> st \<pi> j" if j: "j < length \<pi>" for j
    using btrace_time[OF j, of M] btrace_evt[OF j, of M] btrace_st[OF j, of M] blockp_le[of M \<pi> j]
    by (simp add: time_def)
  then show ?thesis by (simp add: data_le_def)
qed

lemma wentries_btrace: "j < length \<pi> \<Longrightarrow> wentries R E (btrace M \<pi>) j = wentries R E \<pi> j"
  by (rule wentries_data_le[OF btrace_le_raw, symmetric]) simp

section \<open>The reading with derived factors satisfies the conditions on a reading\<close>

lemma dtr_keeps: "keeps (dtr \<Delta>)"
  by (simp add: keeps_def dtr_time dtr_evt)

lemma dtr_tcausal: "tcausal (dtr \<Delta>)"
  unfolding tcausal_def
proof (intro allI)
  fix fs and \<pi> \<rho> :: ctrace
  from btrace_append[of "max_age fs" \<pi> \<rho>] obtain \<rho>'
    where b: "btrace (max_age fs) (\<pi> @ \<rho>) = btrace (max_age fs) \<pi> @ \<rho>'" by blast
  have c: "causal (dreadc \<Delta>)" by (rule dread_causal[OF raw_causal])
  from dtrace_append[OF c, of "btrace (max_age fs) \<pi>" \<rho>'] obtain \<rho>''
    where d: "dtrace (dreadc \<Delta>) (btrace (max_age fs) \<pi> @ \<rho>') = dtrace (dreadc \<Delta>) (btrace (max_age fs) \<pi>) @ \<rho>''"
    by blast
  show "take (length \<pi>) (dtr \<Delta> fs (\<pi> @ \<rho>)) = dtr \<Delta> fs \<pi>"
    by (simp add: dtr_def b d)
qed

lemma dtr_tmono: "tmono (dtr \<Delta>)"
  unfolding tmono_def
proof (intro allI impI)
  fix fs and \<pi> \<pi>' :: ctrace assume le: "data_le \<pi> \<pi>'"
  show "data_le (dtr \<Delta> fs \<pi>) (dtr \<Delta> fs \<pi>')"
    unfolding dtr_def by (rule dtrace_data_le[OF dread_dmono[OF raw_dmono] btrace_data_le[OF le]])
qed

section \<open>The main theorems of the evaluator with derived factors\<close>

text \<open>Finality: \<open>run_final\<close> with \<open>run_d \<Delta>\<close> in place of \<open>run\<close>, for every table of derived
  names, every specification and every list of observations.\<close>

theorem run_d_final:
  assumes i: "i < length (run_d \<Delta> sp obs)" and dec: "decided (run_d \<Delta> sp obs ! i)"
  shows "same_verdict (run_d \<Delta> sp obs ! i) (run_d \<Delta> sp (obs @ more) ! i)
         \<or> (\<exists>j. run_d \<Delta> sp (obs @ more) = [LTimeOrder j])
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_d \<Delta> sp (obs @ more)))"
  unfolding run_d_dtr
  by (rule run_r_final[OF dtr_keeps dtr_tcausal i[unfolded run_d_dtr] dec[unfolded run_d_dtr]])

text \<open>More data: \<open>run_data_mono\<close> with \<open>run_d \<Delta>\<close> in place of \<open>run\<close>.\<close>

theorem run_d_data_mono:
  assumes pf: "present_free_spec sp" and le: "obs_le obs obs'"
    and ok: "LTypes None \<in> set (run_d \<Delta> sp obs)" and i: "i < length (run_d \<Delta> sp obs)"
  shows "(length (run_d \<Delta> sp obs') = length (run_d \<Delta> sp obs) \<and> line_refines (run_d \<Delta> sp obs ! i) (run_d \<Delta> sp obs' ! i))
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_d \<Delta> sp obs'))"
  unfolding run_d_dtr
  by (rule run_r_data_mono[OF dtr_keeps dtr_tmono pf le ok[unfolded run_d_dtr] i[unfolded run_d_dtr]])

text \<open>Conservative: with no derived name the evaluator is the evaluator of the core. A
  specification without derived names gets the report it gets today.\<close>

lemma dread_empty: "dread num T nv bv Map.empty B = B"
  by (intro ext) (simp add: dread_def)

theorem run_d_conservative: "run_d Map.empty = run"
  by (simp add: run_d_def dread_empty dtrace_raw run_r_btrace)

text \<open>Noninterference: the report does not depend on the values of hidden factors, whatever
  the derived names are (the shape of \<open>run_noninterference\<close>).\<close>

theorem run_d_noninterference:
  assumes "erase_obs (hidden fs) obs = erase_obs (hidden fs) obs'"
  shows "run_d \<Delta> (Spec fs blk invs) obs = run_d \<Delta> (Spec fs blk invs) obs'"
  unfolding run_d_dtr by (rule run_r_noninterference[OF assms])

text \<open>Activation on more data: an activated report stays activated.\<close>

theorem run_d_activation_mono:
  assumes "obs_le obs obs'" and "LActivation True \<in> set (run_d \<Delta> sp obs)"
  shows "LActivation True \<in> set (run_d \<Delta> sp obs')"
  using run_r_activation_mono[OF dtr_keeps dtr_tmono assms(1), of \<Delta> sp] assms(2)
  by (simp add: run_d_dtr)

section \<open>A defined derived value survives more data\<close>

text \<open>A sum that has a value is the sum for every completion of the data, and a count reads no
  data at all. So on the trace of the evaluator a derived value, once defined, is kept when the
  recorded states carry more data, and a condition without PRESENT and DEFAULT that reads it
  keeps a definite answer, as in \<open>T2_monotone\<close>.\<close>

corollary derived_value_data_mono:
  assumes le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
    and v: "st (dtr \<Delta> fs \<pi>) j y = Some v"
  shows "st (dtr \<Delta> fs \<pi>') j y = Some v"
proof -
  have le': "data_le (dtr \<Delta> fs \<pi>) (dtr \<Delta> fs \<pi>')"
    using dtr_tmono le unfolding tmono_def by blast
  have "st (dtr \<Delta> fs \<pi>) j \<sqsubseteq> st (dtr \<Delta> fs \<pi>') j"
    using data_le_st[OF le'] j by simp
  from info_leD[OF this v] show ?thesis .
qed

corollary derived_cond_data_mono:
  assumes e: "present_free e" and le: "data_le \<pi> \<pi>'" and j: "j < length \<pi>"
    and b: "eval e (st (dtr \<Delta> fs \<pi>) j) = Some b"
  shows "eval e (st (dtr \<Delta> fs \<pi>') j) = Some b"
proof -
  have le': "data_le (dtr \<Delta> fs \<pi>) (dtr \<Delta> fs \<pi>')"
    using dtr_tmono le unfolding tmono_def by blast
  have "st (dtr \<Delta> fs \<pi>) j \<sqsubseteq> st (dtr \<Delta> fs \<pi>') j"
    using data_le_st[OF le'] j by simp
  from T2_monotone[OF e this b] show ?thesis .
qed

section \<open>A stale summand\<close>

text \<open>A summand is read after the stale factors are removed, in the blocked state of its own
  entry. If the factor of the summand is under \<open>MAX_AGE m\<close> and \<open>ON_STALE BLOCK\<close> and is stale at
  an entry of the window, the summand of that entry is absent and the strict sum has no
  value. This is the rule of the core, a stale factor is an absent one (\<open>stale_absent\<close>,
  \<open>blockp_stale_absent\<close>), at the entry where the summand is read: the sum sees at that entry
  what every condition evaluated at that entry sees.\<close>

theorem stale_summand_sum_undefined:
  assumes M: "M f = Some m" and j: "j < length \<pi>"
    and i: "i \<in> set (wentries R E \<pi> j)" and stale: "\<not> fresh m [f] \<pi> i"
  shows "wsum num raw (f # q) R E (btrace M \<pi>) j = None"
proof -
  have il: "i < length \<pi>" using i j by (simp add: wentries_iff)
  have "raw (btrace M \<pi>) i (f # q) = None"
    using M stale il by (simp add: raw_def btrace_st blockp_def)
  then have "Option.bind (raw (btrace M \<pi>) i (f # q)) num = None" by simp
  moreover have "i \<in> set (wentries R E (btrace M \<pi>) j)" using i j by (simp add: wentries_btrace)
  ultimately show ?thesis unfolding wsum_strict by blast
qed

text \<open>The candidate of the sum with the candidate is read in the blocked state of the current
  entry: a stale amount gives no total.\<close>

theorem stale_candidate_tot_undefined:
  assumes M: "M f = Some m" and j: "j < length \<pi>"
    and nE: "\<not> E (evt (\<pi> ! j))" and stale: "\<not> fresh m [f] \<pi> j"
  shows "wtot num raw (f # q) R E (btrace M \<pi>) j = None"
proof -
  have "raw (btrace M \<pi>) j (f # q) = None"
    using M stale j by (simp add: raw_def btrace_st blockp_def)
  then show ?thesis using nE j by (simp add: wtot_def btrace_evt lift2_None)
qed

text \<open>In the state on which the evaluator computes its verdicts, the derived name then has no
  value: a comparison with it is undefined, the monitor blocks, and there is no breach
  (\<open>cmp_absent_name\<close>, \<open>undefined_guard_blocks_not_breach\<close>).\<close>

corollary run_d_stale_summand:
  assumes y: "\<Delta> y = Some (DSum (f # q) R E)" and M: "max_age fs f = Some m" and j: "j < length \<pi>"
    and i: "i \<in> set (wentries R E \<pi> j)" and stale: "\<not> fresh m [f] \<pi> i"
  shows "st (dtr \<Delta> fs \<pi>) j y = None"
  using stale_summand_sum_undefined[where M = "max_age fs" and f = f and num = num_of and q = q, OF M j i stale] y j
  by (simp add: dtr_derived)

corollary run_d_stale_candidate:
  assumes y: "\<Delta> y = Some (DTot (f # q) R E)" and M: "max_age fs f = Some m" and j: "j < length \<pi>"
    and nE: "\<not> E (evt (\<pi> ! j))" and stale: "\<not> fresh m [f] \<pi> j"
  shows "st (dtr \<Delta> fs \<pi>) j y = None"
  using stale_candidate_tot_undefined[where M = "max_age fs" and f = f and num = num_of and q = q and R = R
      and E = E and \<pi> = \<pi> and j = j and m = m, OF M j nE stale] y j
  by (simp add: dtr_derived)

section \<open>A derived name over a name without values: a hidden factor\<close>

text \<open>If the name \<open>x\<close> has no value at any entry up to \<open>j\<close>, the sum over \<open>x\<close> has no value at
  \<open>j\<close> unless its window is empty; the sum with the candidate has none whenever the window
  relation holds between the time of \<open>j\<close> and itself, as it does for a sliding window of
  length \<open>W \<ge> 0\<close> and for a calendar window; \<open>DPast\<close> has none.\<close>

lemma wsum_absent:
  assumes "\<And>i. i \<le> j \<Longrightarrow> B \<pi> i x = None"
  shows "wsum num B x R E \<pi> j = (if wentries R E \<pi> j = [] then Some 0 else None)"
proof (cases "wentries R E \<pi> j = []")
  case True
  then show ?thesis by (simp add: wsum_empty)
next
  case False
  then obtain i where i: "i \<in> set (wentries R E \<pi> j)" by (cases "wentries R E \<pi> j") auto
  then have "i \<le> j" by (simp add: wentries_iff)
  then have "Option.bind (B \<pi> i x) num = None" using assms by simp
  with i have "wsum num B x R E \<pi> j = None" unfolding wsum_strict by blast
  with False show ?thesis by simp
qed

lemma wtot_absent:
  assumes a: "\<And>i. i \<le> j \<Longrightarrow> B \<pi> i x = None" and rf: "R (time \<pi> j) (time \<pi> j)"
  shows "wtot num B x R E \<pi> j = None"
proof (cases "E (evt (\<pi> ! j))")
  case True
  then have "j \<in> set (wentries R E \<pi> j)" using rf by (simp add: wentries_iff)
  then have "wentries R E \<pi> j \<noteq> []" by auto
  with True show ?thesis by (simp add: wtot_def wsum_absent[where B = B, OF a])
next
  case False
  then show ?thesis using a[of j] by (simp add: wtot_def lift2_None)
qed

text \<open>The evaluator removes the hidden factors before anything else, so on the trace it
  reads a complex name that starts with a hidden factor has no value at any entry.\<close>

lemma hidden_absent:
  assumes "f \<in> set (hidden fs)" and "i < length obs"
  shows "st (btrace M (raw_trace (erase_obs (hidden fs) obs))) i (f # q) = None"
  using erase_btrace(1)[OF assms(2), of M "hidden fs" "f # q"] assms(1) by simp

theorem hidden_dtot_undefined:
  assumes h: "f \<in> set (hidden fs)" and y: "\<Delta> y = Some (DTot (f # q) R E)"
    and rf: "\<And>t. R t t" and j: "j < length obs"
  shows "st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) j y = None"
proof -
  let ?\<rho> = "raw_trace (erase_obs (hidden fs) obs)"
  let ?\<beta> = "btrace (max_age fs) ?\<rho>"
  have jl: "j < length ?\<rho>" using j by (simp add: length_raw_trace)
  have a: "raw ?\<beta> i (f # q) = None" if "i \<le> j" for i
  proof -
    have "i < length obs" using that j by simp
    from hidden_absent[OF h this] show ?thesis by (simp add: raw_def)
  qed
  have "wtot num_of raw (f # q) R E ?\<beta> j = None"
    by (rule wtot_absent[where B = raw, OF a rf])
  then show ?thesis using y jl by (simp add: dtr_derived)
qed

theorem hidden_dsum_undefined:
  assumes h: "f \<in> set (hidden fs)" and y: "\<Delta> y = Some (DSum (f # q) R E)" and j: "j < length obs"
  shows "st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) j y
       = (if wentries R E (raw_trace obs) j = [] then Some (ANum 0) else None)"
proof -
  let ?\<rho> = "raw_trace (erase_obs (hidden fs) obs)"
  let ?\<beta> = "btrace (max_age fs) ?\<rho>"
  have jl: "j < length ?\<rho>" using j by (simp add: length_raw_trace)
  have a: "raw ?\<beta> i (f # q) = None" if "i \<le> j" for i
  proof -
    have "i < length obs" using that j by simp
    from hidden_absent[OF h this] show ?thesis by (simp add: raw_def)
  qed
  have te: "time ?\<rho> i = time (raw_trace obs) i \<and> evt (?\<rho> ! i) = evt (raw_trace obs ! i)" if "i \<le> j" for i
  proof -
    have "i < length obs" using that j by simp
    from erase_time_evt[OF this] show ?thesis by simp
  qed
  have w1: "wentries R E ?\<beta> j = wentries R E ?\<rho> j" by (rule wentries_btrace[OF jl])
  have w2: "wentries R E ?\<rho> j = wentries R E (raw_trace obs) j"
    unfolding wentries_def
  proof (rule filter_cong[OF refl])
    fix i assume "i \<in> set [0..<Suc j]"
    then have ij: "i \<le> j" by (simp add: less_Suc_eq_le del: upt_Suc)
    show "(E (evt (?\<rho> ! i)) \<and> R (time ?\<rho> i) (time ?\<rho> j))
        = (E (evt (raw_trace obs ! i)) \<and> R (time (raw_trace obs) i) (time (raw_trace obs) j))"
      using te[OF ij] te[OF order_refl] by simp
  qed
  have w: "wentries R E ?\<beta> j = wentries R E (raw_trace obs) j" using w1 w2 by simp
  have "wsum num_of raw (f # q) R E ?\<beta> j = (if wentries R E ?\<beta> j = [] then Some 0 else None)"
    by (rule wsum_absent[where B = raw, OF a])
  then show ?thesis using y jl by (simp add: dtr_derived w)
qed

theorem hidden_dpast_undefined:
  assumes h: "f \<in> set (hidden fs)" and y: "\<Delta> y = Some (DPast (f # q) k)" and j: "j < length obs"
  shows "st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) j y = None"
proof -
  let ?\<rho> = "raw_trace (erase_obs (hidden fs) obs)"
  have jl: "j < length ?\<rho>" using j by (simp add: length_raw_trace)
  have "raw (btrace (max_age fs) ?\<rho>) j (f # q) = None"
    using hidden_absent[OF h j] by (simp add: raw_def)
  then show ?thesis using y jl by (simp add: dtr_derived)
qed

text \<open>So the monitor of a limit on the total over a hidden factor blocks every action and
  records no breach: the comparison is undefined in every state the evaluator reads.\<close>

corollary hidden_dtot_blocks:
  fixes l :: "(path, atom) vexp"
  assumes h: "f \<in> set (hidden fs)" and y: "\<Delta> y = Some (DTot (f # q) R E)"
    and rf: "\<And>t. R t t" and j: "1 \<le> j" "j < length obs"
  defines "\<delta> \<equiv> dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))"
  shows "blocks (ELt l (VName y)) (st \<delta> (j - 1))" and "\<not> forbidden s a (ELt l (VName y)) \<delta> j"
proof -
  have "j - 1 < length obs" using j by simp
  from hidden_dtot_undefined[where R = R and \<Delta> = \<Delta> and y = y, OF h y rf this]
  have "y \<notin> dom (st \<delta> (j - 1))"
    by (simp add: \<delta>_def domIff)
  then have e: "eval (ELt l (VName y)) (st \<delta> (j - 1)) = None" by (rule cmp_absent_name(2))
  show "blocks (ELt l (VName y)) (st \<delta> (j - 1))" and "\<not> forbidden s a (ELt l (VName y)) \<delta> j"
    by (rule undefined_guard_blocks_not_breach[OF e])+
qed

section \<open>A derived name in a deadline\<close>

text \<open>A deadline or a start read from a factor (\<open>BY f\<close>, \<open>FROM f\<close>, the deadline of a fallback, of
  \<open>EVENTUALLY \<dots> WITHIN\<close>) is resolved once, in the state of entry 0, and needs a time. A computed
  value is a number or a truth value, never a time, so a deadline read from a derived name
  never resolves, and the specification is never activated.\<close>

lemma dval_not_time: "dval num T ANum ABool B d \<pi> j = Some w \<Longrightarrow> time_of w = None"
  by (cases d) auto

theorem derived_deadline_unresolved:
  assumes "\<Delta> y = Some d"
  shows "resolve time_of \<tau> (dread num T ANum ABool \<Delta> B \<pi> j) (DFactor y k) = None"
proof (cases "dval num T ANum ABool B d \<pi> j")
  case None
  then show ?thesis using assms by (simp add: dread_def)
next
  case (Some w)
  from dval_not_time[OF Some] Some show ?thesis using assms by (simp add: dread_def)
qed

theorem run_d_derived_deadline:
  assumes y: "\<Delta> y = Some d"
    and dl: "(\<exists>t \<in> set blk. DFactor y k \<in> set (deadlines t))
           \<or> (\<exists>x \<in> set invs. DFactor y k \<in> set (sinv_deadlines (snd x)))"
  shows "run_d \<Delta> (Spec fs blk invs) obs = [LActivation False]
       \<or> (\<exists>j. run_d \<Delta> (Spec fs blk invs) obs = [LTimeOrder j])"
proof (cases "time_order (erase_obs (hidden fs) obs)")
  case (Some j)
  then show ?thesis by (simp add: run_d_dtr run_r_def evaluate_r_def)
next
  case None
  let ?O = "erase_obs (hidden fs) obs"
  have "evaluate_trace_r (dtr \<Delta>) (Spec fs blk invs) ?O = [LActivation False]"
  proof (cases "?O = []")
    case True
    then show ?thesis by (simp add: evaluate_trace_r_def)
  next
    case False
    then have l: "0 < length (raw_trace ?O)" by (simp add: length_raw_trace erase_obs_def)
    let ?\<pi> = "dtr \<Delta> fs (raw_trace ?O)"
    have r: "resolve time_of (time ?\<pi> 0) (st ?\<pi> 0) (DFactor y k) = None"
      unfolding dtr_st[OF l] by (rule derived_deadline_unresolved[where \<Delta> = \<Delta> and y = y, OF y])
    have "\<not> activates time_of (time ?\<pi> 0) (st ?\<pi> 0) blk
        \<or> \<not> inv_activates time_of (time ?\<pi> 0) (st ?\<pi> 0) (map snd invs)"
    proof (rule disjE[OF dl])
      assume "\<exists>t \<in> set blk. DFactor y k \<in> set (deadlines t)"
      then obtain t where "t \<in> set blk" "DFactor y k \<in> set (deadlines t)" by blast
      with r have "\<not> activates time_of (time ?\<pi> 0) (st ?\<pi> 0) blk"
        unfolding activates_def by blast
      then show ?thesis by blast
    next
      assume "\<exists>x \<in> set invs. DFactor y k \<in> set (sinv_deadlines (snd x))"
      then obtain x where x: "x \<in> set invs" "DFactor y k \<in> set (sinv_deadlines (snd x))" by blast
      then have "snd x \<in> set (map snd invs)" by simp
      with r x(2) have "\<not> inv_activates time_of (time ?\<pi> 0) (st ?\<pi> 0) (map snd invs)"
        unfolding inv_activates_def by blast
      then show ?thesis by blast
    qed
    then show ?thesis by (auto simp: evaluate_trace_r_def Let_def)
  qed
  with None show ?thesis by (simp add: run_d_dtr run_r_def evaluate_r_def)
qed

section \<open>The reset of a window is an event\<close>

text \<open>\<open>phase_since\<close> reads events and times only. After a reset event at entry \<open>r\<close> the window
  has not started, until the next event \<open>E\<close>, and that event starts a new window counted from
  its own time. No assumption is made on the states: the reset counts whether or not the
  factor whose arrival it is has a value at that entry in the reading of the evaluator.\<close>

lemma seg_start_gt: "r \<le> j \<Longrightarrow> R (evt (\<pi> ! r)) \<Longrightarrow> r < seg_start R \<pi> j"
proof (induction j)
  case 0
  then show ?case by simp
next
  case (Suc j)
  show ?case
  proof (cases "R (evt (\<pi> ! Suc j))")
    case True
    with Suc.prems show ?thesis by simp
  next
    case False
    with Suc.prems have "r \<noteq> Suc j" by auto
    with Suc.prems have "r \<le> j" by simp
    from Suc.IH[OF this Suc.prems(2)] False show ?thesis by simp
  qed
qed

lemma seg_start_at_reset: "R (evt (\<pi> ! r)) \<Longrightarrow> seg_start R \<pi> r = Suc r"
  by (cases r) simp_all

theorem since_reset_by_event:
  assumes r: "r \<le> j" and rv: "Rv (evt (\<pi> ! r))" and nE: "\<And>i. r < i \<Longrightarrow> i \<le> j \<Longrightarrow> \<not> E (evt (\<pi> ! i))"
  shows "phase_since E Rv k \<pi> j = NotYet"
proof -
  have s: "r < seg_start Rv \<pi> j" by (rule seg_start_gt[where R = Rv and \<pi> = \<pi>, OF r rv])
  have "\<not> (seg_start Rv \<pi> j \<le> i \<and> E (evt (\<pi> ! i)))" if "i < Suc j" for i
    using s nE[of i] that by auto
  then have "find (\<lambda>i. seg_start Rv \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j] = None"
    unfolding find_upt_None_iff by blast
  then show ?thesis by (simp add: phase_since_def del: upt_Suc)
qed

theorem since_new_window:
  assumes re: "r < e" and ej: "e \<le> j" and rv: "Rv (evt (\<pi> ! r))"
    and noR: "\<And>i. r < i \<Longrightarrow> i \<le> j \<Longrightarrow> \<not> Rv (evt (\<pi> ! i))"
    and Ee: "E (evt (\<pi> ! e))" and first: "\<And>i. r < i \<Longrightarrow> i < e \<Longrightarrow> \<not> E (evt (\<pi> ! i))"
  shows "phase_since E Rv k \<pi> j = (if time \<pi> j - time \<pi> e \<le> k then Running else Over)"
proof -
  have rj: "r \<le> j" using re ej by simp
  have "seg_start Rv \<pi> j = seg_start Rv \<pi> r"
    by (rule seg_start_stable[OF rj]) (use noR in blast)
  then have s: "seg_start Rv \<pi> j = Suc r"
    by (simp add: seg_start_at_reset[where R = Rv and \<pi> = \<pi> and r = r, OF rv])
  have "find (\<lambda>i. Suc r \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j] = Some e"
    unfolding find_upt_Some_iff using re ej Ee first by auto
  then show ?thesis by (simp add: phase_since_def s del: upt_Suc)
qed

text \<open>In the state on which the evaluator computes its verdicts: after a reset and before the
  next event \<open>E\<close> the derived name is false, with no assumption on the data.\<close>

corollary run_d_since_reset:
  assumes y: "\<Delta> y = Some (DSince E Rv k)" and j: "j < length \<pi>" and r: "r \<le> j"
    and rv: "Rv (evt (\<pi> ! r))" and nE: "\<And>i. r < i \<Longrightarrow> i \<le> j \<Longrightarrow> \<not> E (evt (\<pi> ! i))"
  shows "st (dtr \<Delta> fs \<pi>) j y = Some (ABool False)"
proof -
  let ?\<beta> = "btrace (max_age fs) \<pi>"
  have e: "evt (?\<beta> ! i) = evt (\<pi> ! i)" if "i \<le> j" for i
    by (rule btrace_evt) (use that j in simp)
  have "phase_since E Rv k ?\<beta> j = NotYet"
    by (rule since_reset_by_event[OF r]) (use r rv nE e in auto)
  then show ?thesis using y j by (simp add: dtr_derived)
qed

section \<open>The types of the computed values\<close>

text \<open>A sum is a Decimal, a count is an Integer, and the other derived factors are Booleans.
  \<open>dprim\<close> is the type a derived name is declared with.\<close>

fun dprim :: "('n, 's, 'a) dfactor \<Rightarrow> prim" where
  "dprim (DSum x R E) = PDec"
| "dprim (DTot x R E) = PDec"
| "dprim (DCnt R E) = PInt"
| "dprim d = PBool"

lemma bind_num_of: "Option.bind z num_of = Some u \<longleftrightarrow> z = Some (ANum u)"
proof (cases z)
  case None
  then show ?thesis by simp
next
  case (Some a)
  then show ?thesis by (cases a) auto
qed

lemma decimal_zero: "decimal 0"
  using decimal_literal[of 0 0] by simp

lemma ssum_decimal:
  assumes "ssum xs = Some q" and "\<And>v. Some v \<in> set xs \<Longrightarrow> decimal v"
  shows "decimal q"
  using assms
proof (induction xs arbitrary: q)
  case Nil
  then show ?case by (simp add: decimal_zero)
next
  case (Cons x xs)
  from Cons.prems(1) obtain v q' where x: "x = Some v" and q': "ssum xs = Some q'" and q: "q = v + q'"
    by (cases x; cases "ssum xs") auto
  have "decimal v" using Cons.prems(2)[of v] x by simp
  moreover have "decimal q'" by (rule Cons.IH[OF q']) (use Cons.prems(2) in simp)
  ultimately show ?case unfolding q by (rule decimal_add)
qed

lemma wsum_decimal:
  assumes s: "wsum num_of B x R E \<pi> j = Some q"
    and dec: "\<And>i u. i \<le> j \<Longrightarrow> B \<pi> i x = Some (ANum u) \<Longrightarrow> decimal u"
  shows "decimal q"
proof (rule ssum_decimal[OF s[unfolded wsum_def]])
  fix v assume "Some v \<in> set (map (\<lambda>i. Option.bind (B \<pi> i x) num_of) (wentries R E \<pi> j))"
  then obtain i where i: "i \<in> set (wentries R E \<pi> j)" and v: "Option.bind (B \<pi> i x) num_of = Some v"
    by auto
  from i have "i \<le> j" by (simp add: wentries_iff)
  moreover from v have "B \<pi> i x = Some (ANum v)" by (simp add: bind_num_of)
  ultimately show "decimal v" by (rule dec)
qed

text \<open>A computed value has the type of its derived factor, if the summands of a sum that are
  numbers are Decimals. A count and a truth value need no assumption.\<close>

theorem dval_well_typed:
  assumes v: "dval num_of T ANum ABool B d \<pi> j = Some w"
    and dec: "\<And>x R E i u. d = DSum x R E \<or> d = DTot x R E \<Longrightarrow> i \<le> j \<Longrightarrow> B \<pi> i x = Some (ANum u) \<Longrightarrow> decimal u"
  shows "interp (dprim d) w"
proof (cases d)
  case (DSum x R E)
  with v obtain q where q: "wsum num_of B x R E \<pi> j = Some q" and w: "w = ANum q" by auto
  have "decimal q" by (rule wsum_decimal[OF q]) (use dec DSum in blast)
  with DSum w show ?thesis by simp
next
  case (DTot x R E)
  with v obtain q where q: "wtot num_of B x R E \<pi> j = Some q" and w: "w = ANum q" by auto
  have d': "decimal u" if "i \<le> j" "B \<pi> i x = Some (ANum u)" for i u
    using dec[of x R E i u] DTot that by blast
  have "decimal q"
  proof (cases "E (evt (\<pi> ! j))")
    case True
    with q have "wsum num_of B x R E \<pi> j = Some q" by (simp add: wtot_def)
    then show ?thesis by (rule wsum_decimal) (rule d')
  next
    case False
    with q obtain q1 q2 where q1: "wsum num_of B x R E \<pi> j = Some q1"
      and q2: "Option.bind (B \<pi> j x) num_of = Some q2" and qq: "q = q1 + q2"
      by (cases "wsum num_of B x R E \<pi> j"; cases "Option.bind (B \<pi> j x) num_of") (auto simp: wtot_def)
    have "decimal q1" using q1 by (rule wsum_decimal) (rule d')
    moreover have "decimal q2" using q2 d'[of j q2] by (simp add: bind_num_of)
    ultimately show ?thesis unfolding qq by (rule decimal_add)
  qed
  with DTot w show ?thesis by simp
next
  case (DCnt R E)
  with v have "w = ANum (of_nat (wcnt R E \<pi> j))" by auto
  with DCnt show ?thesis by (simp add: int_rat_def)
next
  case (DRecent E k)
  with v show ?thesis by auto
next
  case (DRunning E k)
  with v show ?thesis by auto
next
  case (DOver E k)
  with v show ?thesis by auto
next
  case (DSince E R k)
  with v show ?thesis by auto
next
  case (DPast x k)
  with v show ?thesis by auto
qed

text \<open>The types of the data are checked on the observations as given (\<open>ill_typed\<close>), before
  and apart from the reading, so a computed value is never the reason of a rejection. A
  factor declared with a primitive type has a value of that type at every entry of
  observations that pass the check.\<close>

lemma typed_atom:
  assumes ty: "ill_typed fs obs = None" and decl: "Fdecl f (TPrim p) m h \<in> set fs"
    and i: "i < length obs" and v: "st (raw_trace obs) i [f] = Some b"
  shows "interp p b"
proof -
  have "wt interp (TOptional (fd_ty (Fdecl f (TPrim p) m h)))
          (denaming (fd_name (Fdecl f (TPrim p) m h)) (fst (obs ! i)))"
    using ty i decl unfolding ill_typed_None by blast
  then have w: "wt interp (TOptional (TPrim p)) (denaming f (fst (obs ! i)))" by simp
  obtain dd \<tau> e where o: "obs ! i = (dd, \<tau>, e)" by (cases "obs ! i") auto
  have "flat dd [f] = Some b" using v i o by (simp add: raw_trace_def st_def)
  then have "flat (fst (obs ! i)) [f] = Some b" using o by simp
  then have "den_path [f] (fst (obs ! i)) = Some (Atom b)" by (simp add: flat_Some)
  then have "denaming f (fst (obs ! i)) = Some (Atom b)" by (simp split: option.splits)
  with w have w': "wt interp (TOptional (TPrim p)) (Some (Atom b :: datum))" by simp
  have "wt interp (TPrim p) (Some (Atom b :: datum))" using w' by (cases rule: wt.cases) auto
  then show ?thesis by (cases rule: wt.cases) auto
qed

text \<open>So, in the state on which the evaluator computes its verdicts, every value of a derived
  name has the type of its derived factor, when the observations pass the type check and the
  summand of a sum is a factor declared Decimal or Integer. Here \<open>obs\<close> are the observations
  that \<open>evaluate_r\<close> receives, the hidden factors already removed.\<close>

theorem run_d_derived_well_typed:
  assumes ty: "ill_typed fs obs = None" and y: "\<Delta> y = Some d"
    and decl: "\<And>x R E. d = DSum x R E \<or> d = DTot x R E \<Longrightarrow>
                \<exists>f p m h. x = [f] \<and> Fdecl f (TPrim p) m h \<in> set fs \<and> (p = PDec \<or> p = PInt)"
    and j: "j < length obs" and v: "st (dtr \<Delta> fs (raw_trace obs)) j y = Some w"
  shows "interp (dprim d) w"
proof -
  let ?\<beta> = "btrace (max_age fs) (raw_trace obs)"
  have jl: "j < length (raw_trace obs)" using j by (simp add: length_raw_trace)
  have v': "dval num_of time_of ANum ABool raw d ?\<beta> j = Some w"
    using v y jl by (simp add: dtr_derived)
  show ?thesis
  proof (rule dval_well_typed[OF v'])
    fix x R E i u
    assume d: "d = DSum x R E \<or> d = DTot x R E" and ij: "i \<le> j" and b: "raw ?\<beta> i x = Some (ANum u)"
    from decl[OF d] obtain f p m h where x: "x = [f]" and f: "Fdecl f (TPrim p) m h \<in> set fs"
      and p: "p = PDec \<or> p = PInt" by blast
    have il: "i < length obs" using ij j by simp
    then have il': "i < length (raw_trace obs)" by (simp add: length_raw_trace)
    have "blockp (max_age fs) (raw_trace obs) i x = Some (ANum u)"
      using b il' by (simp add: raw_def btrace_st)
    then have "st (raw_trace obs) i x = Some (ANum u)" by (rule info_leD[OF blockp_le])
    then have "st (raw_trace obs) i [f] = Some (ANum u)" using x by simp
    from typed_atom[OF ty f il this] have "interp p (ANum u)" .
    with p show "decimal u" using interp_int_dec[of "ANum u"] by auto
  qed
qed

section \<open>The tick that a host records before an action\<close>

text \<open>\<open>host_ticks s a x \<pi>\<close>: every entry whose event is the action \<open>a\<close> of \<open>s\<close> has an entry
  before it; that entry has the time of the action, its event is not the action \<open>a\<close> of \<open>s\<close>,
  and the name \<open>x\<close> has in its state the value it has in the state of the action. This is
  how a host records an action it is about to take (evaluator/README.md, "--last";
  parser/triel_host.py): a tick with the time and the data of the decision, then the
  action.\<close>

definition host_ticks :: "'s \<Rightarrow> 'a \<Rightarrow> 'n \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> bool" where
  "host_ticks s a x \<pi> \<longleftrightarrow> (\<forall>j < length \<pi>. does s a (evt (\<pi> ! j)) \<longrightarrow>
       0 < j \<and> time \<pi> (j - 1) = time \<pi> j \<and> \<not> does s a (evt (\<pi> ! (j - 1))) \<and> st \<pi> (j - 1) x = st \<pi> j x)"

lemma host_ticksD:
  assumes "host_ticks s a x \<pi>" and "j < length \<pi>" and "does s a (evt (\<pi> ! j))"
  shows "0 < j" and "time \<pi> (j - 1) = time \<pi> j" and "\<not> does s a (evt (\<pi> ! (j - 1)))"
    and "st \<pi> (j - 1) x = st \<pi> j x"
  using assms unfolding host_ticks_def by blast+

section \<open>Sums of selected summands\<close>

text \<open>A strict sum over fewer entries, when the summands left out are not negative: it has a
  value if the larger sum has one, and the value is not greater.\<close>

lemma ssum_filter_le:
  assumes "ssum (map f (filter Q xs)) = Some q"
    and "\<And>i. i \<in> set xs \<Longrightarrow> P i \<Longrightarrow> Q i"
    and "\<And>i v. i \<in> set xs \<Longrightarrow> Q i \<Longrightarrow> f i = Some v \<Longrightarrow> 0 \<le> v"
  shows "\<exists>q'. ssum (map f (filter P xs)) = Some q' \<and> q' \<le> q"
  using assms
proof (induction xs arbitrary: q)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have pq: "Q i" if "i \<in> set xs" "P i" for i using Cons.prems(2)[of i] that by simp
  have nn: "0 \<le> v" if "i \<in> set xs" "Q i" "f i = Some v" for i v
    using Cons.prems(3)[of i v] that by simp
  show ?case
  proof (cases "Q x")
    case True
    with Cons.prems(1) obtain v q0 where fx: "f x = Some v"
      and q0: "ssum (map f (filter Q xs)) = Some q0" and q: "q = v + q0"
      by (cases "f x"; cases "ssum (map f (filter Q xs))") auto
    have "\<exists>q0'. ssum (map f (filter P xs)) = Some q0' \<and> q0' \<le> q0"
    proof (rule Cons.IH[OF q0])
      fix i assume "i \<in> set xs" and "P i"
      then show "Q i" by (rule pq)
    next
      fix i v assume "i \<in> set xs" and "Q i" and "f i = Some v"
      then show "0 \<le> v" by (rule nn)
    qed
    then obtain q0' where q0': "ssum (map f (filter P xs)) = Some q0'"
      and le: "q0' \<le> q0" by blast
    have v0: "0 \<le> v" using Cons.prems(3)[of x v] True fx by simp
    show ?thesis
    proof (cases "P x")
      case True
      with fx q0' le q show ?thesis by simp
    next
      case False
      with q0' le q v0 show ?thesis by simp
    qed
  next
    case False
    then have np: "\<not> P x" using Cons.prems(2)[of x] by auto
    from False Cons.prems(1) have qq: "ssum (map f (filter Q xs)) = Some q" by simp
    have "\<exists>q'. ssum (map f (filter P xs)) = Some q' \<and> q' \<le> q"
    proof (rule Cons.IH[OF qq])
      fix i assume "i \<in> set xs" and "P i"
      then show "Q i" by (rule pq)
    next
      fix i v assume "i \<in> set xs" and "Q i" and "f i = Some v"
      then show "0 \<le> v" by (rule nn)
    qed
    with np show ?thesis by simp
  qed
qed

text \<open>A strict sum that has a value keeps it when every summand is read from a state with
  more data.\<close>

lemma ssum_map_mono:
  assumes "ssum (map f xs) = Some q" and "\<And>i v. i \<in> set xs \<Longrightarrow> f i = Some v \<Longrightarrow> g i = Some v"
  shows "ssum (map g xs) = Some q"
  using assms
proof (induction xs arbitrary: q)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  from Cons.prems(1) obtain v q0 where fx: "f x = Some v" and q0: "ssum (map f xs) = Some q0"
    and q: "q = v + q0"
    by (cases "f x"; cases "ssum (map f xs)") auto
  have "g x = Some v" using Cons.prems(2)[of x v] fx by simp
  moreover have "ssum (map g xs) = Some q0"
  proof (rule Cons.IH[OF q0])
    fix i u assume "i \<in> set xs" and "f i = Some u"
    then show "g i = Some u" using Cons.prems(2)[of i u] by simp
  qed
  ultimately show ?case using q by simp
qed

text \<open>The entries below \<open>n\<close> that satisfy a predicate: there are none, or there is a last
  one.\<close>

lemma filter_upt_last:
  "filter A [0..<n] = [] \<or> (\<exists>j < n. A j \<and> filter A [0..<n] = filter A [0..<j] @ [j])"
proof (induction n)
  case 0
  show ?case by simp
next
  case (Suc n)
  show ?case
  proof (cases "A n")
    case True
    then have "n < Suc n \<and> A n \<and> filter A [0..<Suc n] = filter A [0..<n] @ [n]" by simp
    then show ?thesis by blast
  next
    case False
    then have e: "filter A [0..<Suc n] = filter A [0..<n]" by simp
    from Suc.IH show ?thesis
    proof
      assume "filter A [0..<n] = []"
      with e show ?thesis by simp
    next
      assume "\<exists>j<n. A j \<and> filter A [0..<n] = filter A [0..<j] @ [j]"
      then obtain j where "j < n" "A j" "filter A [0..<n] = filter A [0..<j] @ [j]" by blast
      with e have "j < Suc n \<and> A j \<and> filter A [0..<Suc n] = filter A [0..<j] @ [j]" by simp
      then show ?thesis by blast
    qed
  qed
qed

section \<open>One action that the monitor does not block\<close>

text \<open>If the monitor of \<open>s MUST_NOT a WHEN lv < y\<close>, with \<open>y\<close> the total with the candidate,
  does not block in the derived state of an entry where the limit \<open>lv\<close> has the number \<open>l\<close>
  as its value, the total with the candidate has a value there and is at most \<open>l\<close>. Nothing
  is assumed about a tick here; the limit is any value expression: a constant or a factor.\<close>

lemma unblocked_wtot_le:
  fixes nv :: "rat \<Rightarrow> 'v :: value_order"
  assumes y: "\<Delta> y = Some (DTot x R E)" and ord: "\<And>p q. vless (nv p) (nv q) \<longleftrightarrow> p < q"
    and j: "j < length \<pi>"
    and lv: "evalV lv (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) j) = Some (nv l)"
    and nb: "\<not> blocks (ELt lv (VName y)) (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) j)"
  shows "\<exists>q. wtot num B x R E \<pi> j = Some q \<and> q \<le> l"
proof -
  define \<sigma> where "\<sigma> = dread num T nv bv \<Delta> B \<pi> j"
  have lv': "evalV lv \<sigma> = Some (nv l)" using lv j by (simp add: \<sigma>_def)
  have e: "eval (ELt lv (VName y)) \<sigma> = Some False"
    using nb j by (simp add: blocks_def \<sigma>_def)
  have sy: "\<sigma> y = map_option nv (wtot num B x R E \<pi> j)" using y by (simp add: \<sigma>_def dread_def)
  from e lv' obtain w where w: "\<sigma> y = Some w" and nl: "\<not> vless (nv l) w"
    by (cases "\<sigma> y") auto
  from w sy obtain q where q: "wtot num B x R E \<pi> j = Some q" and wq: "w = nv q" by auto
  from nl wq ord have "q \<le> l" by auto
  with q show ?thesis by blast
qed

text \<open>The action at entry \<open>j\<close> is not blocked, the entry before it is not a contributing entry
  and gives \<open>x\<close> the value of the action. Then the amounts of any selection \<open>P\<close> of earlier
  contributing entries that lie in the window of the entry before \<open>j\<close>, together with the
  amount of \<open>j\<close>, add up to at most the limit, provided the amounts of the earlier
  contributing entries are not negative: the total that the monitor compared with the limit
  contains all of them.\<close>

lemma spend_le_last:
  fixes nv :: "rat \<Rightarrow> 'v :: value_order"
  assumes y: "\<Delta> y = Some (DTot x R E)" and ord: "\<And>p q. vless (nv p) (nv q) \<longleftrightarrow> p < q"
    and j0: "0 < j" and j: "j < length \<pi>" and nE: "\<not> E (evt (\<pi> ! (j - 1)))"
    and sv: "B \<pi> (j - 1) x = B \<pi> j x"
    and lv: "evalV lv (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) (j - 1)) = Some (nv l)"
    and nb: "\<not> blocks (ELt lv (VName y)) (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) (j - 1))"
    and win: "\<And>i. i < j \<Longrightarrow> E (evt (\<pi> ! i)) \<Longrightarrow> P i \<Longrightarrow> R (time \<pi> i) (time \<pi> (j - 1))"
    and nn: "\<And>i q. i < j \<Longrightarrow> E (evt (\<pi> ! i)) \<Longrightarrow> Option.bind (B \<pi> i x) num = Some q \<Longrightarrow> 0 \<le> q"
  shows "\<exists>q. ssum (map (\<lambda>i. Option.bind (B \<pi> i x) num)
                (filter (\<lambda>i. E (evt (\<pi> ! i)) \<and> P i) [0..<j] @ [j])) = Some q \<and> q \<le> l"
proof -
  let ?f = "\<lambda>i. Option.bind (B \<pi> i x) num"
  let ?S = "\<lambda>i. E (evt (\<pi> ! i)) \<and> P i"
  let ?Q = "\<lambda>i. E (evt (\<pi> ! i)) \<and> R (time \<pi> i) (time \<pi> (j - 1))"
  have j1: "j - 1 < length \<pi>" using j by simp
  from unblocked_wtot_le[where \<Delta> = \<Delta> and y = y and nv = nv and B = B and \<pi> = \<pi> and j = "j - 1"
      and E = E and R = R and x = x and num = num and T = T and bv = bv and l = l and lv = lv,
      OF y ord j1 lv nb]
  obtain q where q: "wtot num B x R E \<pi> (j - 1) = Some q" and ql: "q \<le> l" by blast
  from q nE obtain q1 v where q1: "wsum num B x R E \<pi> (j - 1) = Some q1" and v: "?f (j - 1) = Some v"
    and qq: "q = q1 + v"
    by (cases "wsum num B x R E \<pi> (j - 1)"; cases "?f (j - 1)") (auto simp: wtot_def)
  have sj: "Suc (j - 1) = j" using j0 by simp
  have "wsum num B x R E \<pi> (j - 1) = ssum (map ?f (filter ?Q [0..<Suc (j - 1)]))"
    by (simp only: wsum_def wentries_def)
  then have q1': "ssum (map ?f (filter ?Q [0..<j])) = Some q1" using q1 by (simp only: sj)
  have "\<exists>q'. ssum (map ?f (filter ?S [0..<j])) = Some q' \<and> q' \<le> q1"
  proof (rule ssum_filter_le[where Q = ?Q and f = ?f and P = ?S, OF q1'])
    fix i assume "i \<in> set [0..<j]" and "E (evt (\<pi> ! i)) \<and> P i"
    then show "E (evt (\<pi> ! i)) \<and> R (time \<pi> i) (time \<pi> (j - 1))" using win[of i] by simp
  next
    fix i u assume "i \<in> set [0..<j]" and "E (evt (\<pi> ! i)) \<and> R (time \<pi> i) (time \<pi> (j - 1))"
      and "Option.bind (B \<pi> i x) num = Some u"
    then show "0 \<le> u" using nn[of i u] by simp
  qed
  then obtain q' where q': "ssum (map ?f (filter ?S [0..<j])) = Some q'" and le: "q' \<le> q1" by blast
  have fj: "?f j = Some v" using v sv by simp
  have "ssum (map ?f (filter ?S [0..<j] @ [j])) = Some (q' + v)"
    using q' fj by (simp add: ssum_snoc)
  moreover have "q' + v \<le> l" using le qq ql by simp
  ultimately show ?thesis by blast
qed

section \<open>The limit over a group of actions\<close>

text \<open>The general form. \<open>P\<close> selects a group of contributing entries. Every action of the group
  has a tick: an entry before it that does not contribute and gives \<open>x\<close> the value of the
  action (\<open>tk\<close>); every earlier action of the group lies in the window of that tick (\<open>win\<close>);
  no action is blocked (\<open>nb\<close>); in the state of the tick of an action of the group the limit
  \<open>lv\<close> is a number, at most \<open>l\<close> (\<open>lim\<close>); the amounts are not negative, and neither is \<open>l\<close>.
  Then the amounts of the group add up to at most \<open>l\<close>. The proof looks at the last action of
  the group. The reading \<open>B\<close> of the summands, the window relation \<open>R\<close> and the value
  expression \<open>lv\<close> of the limit are arbitrary.\<close>

theorem group_spend_le:
  fixes nv :: "rat \<Rightarrow> 'v :: value_order"
  assumes y: "\<Delta> y = Some (DTot x R E)" and ord: "\<And>p q. vless (nv p) (nv q) \<longleftrightarrow> p < q"
    and nb: "\<And>j. 0 < j \<Longrightarrow> j < length \<pi> \<Longrightarrow> E (evt (\<pi> ! j)) \<Longrightarrow>
               \<not> blocks (ELt lv (VName y)) (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) (j - 1))"
    and lim: "\<And>j. 0 < j \<Longrightarrow> j < length \<pi> \<Longrightarrow> E (evt (\<pi> ! j)) \<Longrightarrow> P j \<Longrightarrow>
               \<exists>l'. evalV lv (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) (j - 1)) = Some (nv l') \<and> l' \<le> l"
    and tk: "\<And>j. j < length \<pi> \<Longrightarrow> E (evt (\<pi> ! j)) \<Longrightarrow> P j \<Longrightarrow>
               0 < j \<and> \<not> E (evt (\<pi> ! (j - 1))) \<and> B \<pi> (j - 1) x = B \<pi> j x"
    and win: "\<And>i j. i < j \<Longrightarrow> j < length \<pi> \<Longrightarrow> E (evt (\<pi> ! i)) \<Longrightarrow> P i \<Longrightarrow> E (evt (\<pi> ! j)) \<Longrightarrow> P j
               \<Longrightarrow> R (time \<pi> i) (time \<pi> (j - 1))"
    and nn: "\<And>j q. j < length \<pi> \<Longrightarrow> E (evt (\<pi> ! j)) \<Longrightarrow> Option.bind (B \<pi> j x) num = Some q \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>i. Option.bind (B \<pi> i x) num)
                (filter (\<lambda>i. E (evt (\<pi> ! i)) \<and> P i) [0..<length \<pi>])) = Some q \<and> q \<le> l"
proof -
  let ?A = "\<lambda>i. E (evt (\<pi> ! i)) \<and> P i"
  let ?f = "\<lambda>i. Option.bind (B \<pi> i x) num"
  from filter_upt_last[of ?A "length \<pi>"] show ?thesis
  proof
    assume "filter ?A [0..<length \<pi>] = []"
    with l0 show ?thesis by simp
  next
    assume "\<exists>j < length \<pi>. ?A j \<and> filter ?A [0..<length \<pi>] = filter ?A [0..<j] @ [j]"
    then obtain j where j: "j < length \<pi>" and Ej: "E (evt (\<pi> ! j))" and Pj: "P j"
      and dec: "filter ?A [0..<length \<pi>] = filter ?A [0..<j] @ [j]" by blast
    from tk[OF j Ej Pj] have j0: "0 < j" and nE: "\<not> E (evt (\<pi> ! (j - 1)))"
      and sv: "B \<pi> (j - 1) x = B \<pi> j x" by blast+
    have nbj: "\<not> blocks (ELt lv (VName y)) (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) (j - 1))"
      by (rule nb[OF j0 j Ej])
    from lim[OF j0 j Ej Pj] obtain l'
      where lvj: "evalV lv (st (dtrace (dread num T nv bv \<Delta> B) \<pi>) (j - 1)) = Some (nv l')"
        and l'l: "l' \<le> l" by blast
    have "\<exists>q. ssum (map ?f (filter ?A [0..<j] @ [j])) = Some q \<and> q \<le> l'"
    proof (rule spend_le_last[where \<Delta> = \<Delta> and y = y and nv = nv and B = B and \<pi> = \<pi> and j = j
          and E = E and R = R and x = x and num = num and T = T and bv = bv and l = l' and P = P
          and lv = lv, OF y ord j0 j nE sv lvj nbj])
      fix i assume "i < j" and "E (evt (\<pi> ! i))" and "P i"
      then show "R (time \<pi> i) (time \<pi> (j - 1))" using win[of i j] j Ej Pj by blast
    next
      fix i q assume "i < j" and "E (evt (\<pi> ! i))" and "Option.bind (B \<pi> i x) num = Some q"
      then show "0 \<le> q" using nn[of i q] j by simp
    qed
    then obtain q where "ssum (map ?f (filter ?A [0..<j] @ [j])) = Some q" and "q \<le> l'" by blast
    with l'l show ?thesis unfolding dec by auto
  qed
qed

section \<open>The limit over every interval of the length of the window\<close>

text \<open>The monitor blocks no action \<open>a\<close> of \<open>s\<close>, in the words of the definition of
  \<open>blocked_action\<close>.\<close>

lemma not_blocked_actionD:
  assumes nb: "\<not> blocked_action s a c (dtrace F \<pi>) j"
    and j0: "0 < j" and j: "j < length \<pi>" and d: "does s a (evt (\<pi> ! j))"
  shows "\<not> blocks c (st (dtrace F \<pi>) (j - 1))"
  using assms by (simp add: blocked_action_def)

text \<open>The sliding window, in the form from which the theorems below follow. The limit is a
  value expression \<open>lv\<close> that is a number, at most \<open>l\<close>, in the state of the tick of every
  action (\<open>lim\<close>). The tick of an action need not have its time: it is enough that it is not
  later (\<open>tk\<close>).\<close>

lemma sliding_spend_le:
  fixes nv :: "rat \<Rightarrow> 'v :: value_order"
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))"
    and ord: "\<And>p q. vless (nv p) (nv q) \<longleftrightarrow> p < q"
    and nb: "\<And>j. \<not> blocked_action s a (ELt lv (VName y)) (dtrace (dread num T nv bv \<Delta> raw) \<pi>) j"
    and lim: "\<And>j. 0 < j \<Longrightarrow> j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow>
               \<exists>l'. evalV lv (st (dtrace (dread num T nv bv \<Delta> raw) \<pi>) (j - 1)) = Some (nv l') \<and> l' \<le> l"
    and tk: "\<And>j. j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow>
               0 < j \<and> time \<pi> (j - 1) \<le> time \<pi> j \<and> \<not> does s a (evt (\<pi> ! (j - 1))) \<and> st \<pi> (j - 1) x = st \<pi> j x"
    and nn: "\<And>j q. j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow> Option.bind (st \<pi> j x) num = Some q \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st \<pi> j x) num)
                (filter (\<lambda>j. does s a (evt (\<pi> ! j)) \<and> t \<le> time \<pi> j \<and> time \<pi> j \<le> t + W) [0..<length \<pi>])) = Some q
           \<and> q \<le> l"
proof -
  let ?P = "\<lambda>j. t \<le> time \<pi> j \<and> time \<pi> j \<le> t + W"
  have "\<exists>q. ssum (map (\<lambda>i. Option.bind (raw \<pi> i x) num)
                (filter (\<lambda>i. does s a (evt (\<pi> ! i)) \<and> ?P i) [0..<length \<pi>])) = Some q \<and> q \<le> l"
  proof (rule group_spend_le[where \<Delta> = \<Delta> and y = y and nv = nv and B = raw and \<pi> = \<pi>
        and E = "does s a" and R = "sliding W" and x = x and num = num and T = T and bv = bv and l = l
        and P = ?P and lv = lv, OF y ord _ _ _ _ _ l0])
    fix j assume "0 < j" and "j < length \<pi>" and "does s a (evt (\<pi> ! j))"
    then show "\<not> blocks (ELt lv (VName y)) (st (dtrace (dread num T nv bv \<Delta> raw) \<pi>) (j - 1))"
      by (rule not_blocked_actionD[OF nb])
  next
    fix j assume "0 < j" and "j < length \<pi>" and "does s a (evt (\<pi> ! j))"
    then show "\<exists>l'. evalV lv (st (dtrace (dread num T nv bv \<Delta> raw) \<pi>) (j - 1)) = Some (nv l') \<and> l' \<le> l"
      by (rule lim)
  next
    fix j assume j: "j < length \<pi>" and d: "does s a (evt (\<pi> ! j))"
    from tk[OF j d]
    show "0 < j \<and> \<not> does s a (evt (\<pi> ! (j - 1))) \<and> raw \<pi> (j - 1) x = raw \<pi> j x"
      by (simp add: raw_def)
  next
    fix i j assume ij: "i < j" and j: "j < length \<pi>" and Pi: "t \<le> time \<pi> i \<and> time \<pi> i \<le> t + W"
      and d: "does s a (evt (\<pi> ! j))" and Pj: "t \<le> time \<pi> j \<and> time \<pi> j \<le> t + W"
    from tk[OF j d] have "time \<pi> (j - 1) \<le> time \<pi> j" by blast
    with Pi Pj show "sliding W (time \<pi> i) (time \<pi> (j - 1))" by (simp add: sliding_def)
  next
    fix j q assume "j < length \<pi>" and "does s a (evt (\<pi> ! j))" and "Option.bind (raw \<pi> j x) num = Some q"
    then show "0 \<le> q" using nn[of j q] by (simp add: raw_def)
  qed
  then show ?thesis by (simp add: raw_def)
qed

text \<open>The end-to-end theorem, on a trace. The window is sliding, of length \<open>W\<close>; \<open>y\<close> is the
  total with the candidate of \<open>x\<close> over the actions \<open>a\<close> of \<open>s\<close>, read in the recorded states
  of the trace; the monitor of \<open>s MUST_NOT a WHEN l < y\<close> blocks no action \<open>a\<close> of \<open>s\<close>; before
  every such action the host recorded a tick (\<open>host_ticks\<close>); an amount that is present is not
  negative; the limit is not negative. Then for every \<open>t\<close>, the amounts of the actions \<open>a\<close> of
  \<open>s\<close> with a time in \<open>[t, t + W]\<close> all have a value, and their sum is at most \<open>l\<close>. The trace
  is arbitrary: its times need not be ordered. The order of the values must be the order of
  the numbers, as it is in the evaluator.\<close>

theorem allowed_spend_le:
  fixes nv :: "rat \<Rightarrow> 'v :: value_order"
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))"
    and ord: "\<And>p q. vless (nv p) (nv q) \<longleftrightarrow> p < q"
    and nb: "\<And>j. \<not> blocked_action s a (ELt (VConst (nv l)) (VName y)) (dtrace (dread num T nv bv \<Delta> raw) \<pi>) j"
    and ht: "host_ticks s a x \<pi>"
    and nn: "\<And>j q. j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow> Option.bind (st \<pi> j x) num = Some q \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st \<pi> j x) num)
                (filter (\<lambda>j. does s a (evt (\<pi> ! j)) \<and> t \<le> time \<pi> j \<and> time \<pi> j \<le> t + W) [0..<length \<pi>])) = Some q
           \<and> q \<le> l"
proof (rule sliding_spend_le[where \<Delta> = \<Delta> and y = y and nv = nv and \<pi> = \<pi> and s = s and a = a and x = x
      and W = W and num = num and T = T and bv = bv and l = l and t = t and lv = "VConst (nv l)",
      OF y ord nb _ _ _ l0])
  fix j
  show "\<exists>l'. evalV (VConst (nv l)) (st (dtrace (dread num T nv bv \<Delta> raw) \<pi>) (j - 1)) = Some (nv l') \<and> l' \<le> l"
    by auto
next
  fix j assume j: "j < length \<pi>" and d: "does s a (evt (\<pi> ! j))"
  from host_ticksD[OF ht j d]
  show "0 < j \<and> time \<pi> (j - 1) \<le> time \<pi> j \<and> \<not> does s a (evt (\<pi> ! (j - 1))) \<and> st \<pi> (j - 1) x = st \<pi> j x"
    by simp
next
  fix j q assume "j < length \<pi>" and "does s a (evt (\<pi> ! j))" and "Option.bind (st \<pi> j x) num = Some q"
  then show "0 \<le> q" by (rule nn)
qed

text \<open>The same on a trace with non-decreasing times, as every trace of an accepted report is,
  without the assumption that the tick has the time of the action: with amounts that are not
  negative, a tick that is earlier than its action only makes the monitor compare a larger
  total with the limit.\<close>

theorem allowed_spend_le_ordered:
  fixes nv :: "rat \<Rightarrow> 'v :: value_order"
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))"
    and ord: "\<And>p q. vless (nv p) (nv q) \<longleftrightarrow> p < q"
    and nb: "\<And>j. \<not> blocked_action s a (ELt (VConst (nv l)) (VName y)) (dtrace (dread num T nv bv \<Delta> raw) \<pi>) j"
    and tr: "is_trace \<pi>"
    and tk: "\<And>j. j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow>
               0 < j \<and> \<not> does s a (evt (\<pi> ! (j - 1))) \<and> st \<pi> (j - 1) x = st \<pi> j x"
    and nn: "\<And>j q. j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow> Option.bind (st \<pi> j x) num = Some q \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st \<pi> j x) num)
                (filter (\<lambda>j. does s a (evt (\<pi> ! j)) \<and> t \<le> time \<pi> j \<and> time \<pi> j \<le> t + W) [0..<length \<pi>])) = Some q
           \<and> q \<le> l"
proof (rule sliding_spend_le[where \<Delta> = \<Delta> and y = y and nv = nv and \<pi> = \<pi> and s = s and a = a and x = x
      and W = W and num = num and T = T and bv = bv and l = l and t = t and lv = "VConst (nv l)",
      OF y ord nb _ _ _ l0])
  fix j
  show "\<exists>l'. evalV (VConst (nv l)) (st (dtrace (dread num T nv bv \<Delta> raw) \<pi>) (j - 1)) = Some (nv l') \<and> l' \<le> l"
    by auto
next
  fix j assume j: "j < length \<pi>" and d: "does s a (evt (\<pi> ! j))"
  have "time \<pi> (j - 1) \<le> time \<pi> j" by (rule time_mono[OF tr _ j]) simp
  with tk[OF j d]
  show "0 < j \<and> time \<pi> (j - 1) \<le> time \<pi> j \<and> \<not> does s a (evt (\<pi> ! (j - 1))) \<and> st \<pi> (j - 1) x = st \<pi> j x"
    by simp
next
  fix j q assume "j < length \<pi>" and "does s a (evt (\<pi> ! j))" and "Option.bind (st \<pi> j x) num = Some q"
  then show "0 \<le> q" by (rule nn)
qed

text \<open>For a calendar window the conclusion about every interval of the length of the window
  is false (two payments on the two sides of the boundary of a period). What the calendar
  window does bound is the amounts of every period: the group of the actions whose time is in
  the period number \<open>c\<close>.\<close>

theorem calendar_spend_le:
  fixes nv :: "rat \<Rightarrow> 'v :: value_order"
  assumes y: "\<Delta> y = Some (DTot x (calendar Pd \<phi>) (does s a))"
    and ord: "\<And>p q. vless (nv p) (nv q) \<longleftrightarrow> p < q"
    and nb: "\<And>j. \<not> blocked_action s a (ELt (VConst (nv l)) (VName y)) (dtrace (dread num T nv bv \<Delta> raw) \<pi>) j"
    and ht: "host_ticks s a x \<pi>"
    and nn: "\<And>j q. j < length \<pi> \<Longrightarrow> does s a (evt (\<pi> ! j)) \<Longrightarrow> Option.bind (st \<pi> j x) num = Some q \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st \<pi> j x) num)
                (filter (\<lambda>j. does s a (evt (\<pi> ! j)) \<and> (time \<pi> j - \<phi>) div Pd = c) [0..<length \<pi>])) = Some q
           \<and> q \<le> l"
proof -
  let ?P = "\<lambda>j. (time \<pi> j - \<phi>) div Pd = c"
  have "\<exists>q. ssum (map (\<lambda>i. Option.bind (raw \<pi> i x) num)
                (filter (\<lambda>i. does s a (evt (\<pi> ! i)) \<and> ?P i) [0..<length \<pi>])) = Some q \<and> q \<le> l"
  proof (rule group_spend_le[where \<Delta> = \<Delta> and y = y and nv = nv and B = raw and \<pi> = \<pi>
        and E = "does s a" and R = "calendar Pd \<phi>" and x = x and num = num and T = T and bv = bv and l = l
        and P = ?P and lv = "VConst (nv l)", OF y ord _ _ _ _ _ l0])
    fix j assume "0 < j" and "j < length \<pi>" and "does s a (evt (\<pi> ! j))"
    then show "\<not> blocks (ELt (VConst (nv l)) (VName y)) (st (dtrace (dread num T nv bv \<Delta> raw) \<pi>) (j - 1))"
      by (rule not_blocked_actionD[OF nb])
  next
    fix j
    show "\<exists>l'. evalV (VConst (nv l)) (st (dtrace (dread num T nv bv \<Delta> raw) \<pi>) (j - 1)) = Some (nv l') \<and> l' \<le> l"
      by auto
  next
    fix j assume j: "j < length \<pi>" and d: "does s a (evt (\<pi> ! j))"
    from host_ticksD[OF ht j d]
    show "0 < j \<and> \<not> does s a (evt (\<pi> ! (j - 1))) \<and> raw \<pi> (j - 1) x = raw \<pi> j x"
      by (simp add: raw_def)
  next
    fix i j assume ij: "i < j" and j: "j < length \<pi>" and Pi: "(time \<pi> i - \<phi>) div Pd = c"
      and d: "does s a (evt (\<pi> ! j))" and Pj: "(time \<pi> j - \<phi>) div Pd = c"
    from host_ticksD(2)[OF ht j d] have "time \<pi> (j - 1) = time \<pi> j" .
    with Pi Pj show "calendar Pd \<phi> (time \<pi> i) (time \<pi> (j - 1))" by (simp add: calendar_def)
  next
    fix j q assume "j < length \<pi>" and "does s a (evt (\<pi> ! j))" and "Option.bind (raw \<pi> j x) num = Some q"
    then show "0 \<le> q" using nn[of j q] by (simp add: raw_def)
  qed
  then show ?thesis by (simp add: raw_def)
qed

section \<open>The limit in the report of the evaluator\<close>

text \<open>The tick of the host on the trace the evaluator reads. The evaluator removes hidden
  factors and stale factors from the states of the raw trace. Both removals treat a tick and
  its action alike: the tick has the time of the action and the event of the action is not
  an arrival, so a factor is fresh at the tick exactly when it is fresh at the action.\<close>

lemma fresh_tick:
  assumes j0: "0 < j" and t: "time \<pi> (j - 1) = time \<pi> j" and na: "evt (\<pi> ! j) \<noteq> Arrival x"
  shows "fresh m x \<pi> (j - 1) \<longleftrightarrow> fresh m x \<pi> j"
  unfolding fresh_def
proof
  assume "\<exists>i \<le> j - 1. evt (\<pi> ! i) = Arrival x \<and> time \<pi> (j - 1) - time \<pi> i \<le> m"
  then obtain i where "i \<le> j - 1" "evt (\<pi> ! i) = Arrival x" "time \<pi> (j - 1) - time \<pi> i \<le> m" by blast
  then have "i \<le> j \<and> evt (\<pi> ! i) = Arrival x \<and> time \<pi> j - time \<pi> i \<le> m" using t by simp
  then show "\<exists>i \<le> j. evt (\<pi> ! i) = Arrival x \<and> time \<pi> j - time \<pi> i \<le> m" by blast
next
  assume "\<exists>i \<le> j. evt (\<pi> ! i) = Arrival x \<and> time \<pi> j - time \<pi> i \<le> m"
  then obtain i where i: "i \<le> j" "evt (\<pi> ! i) = Arrival x" "time \<pi> j - time \<pi> i \<le> m" by blast
  then have "i \<noteq> j" using na by auto
  with i(1) j0 have "i \<le> j - 1" by simp
  with i t have "i \<le> j - 1 \<and> evt (\<pi> ! i) = Arrival x \<and> time \<pi> (j - 1) - time \<pi> i \<le> m" by simp
  then show "\<exists>i \<le> j - 1. evt (\<pi> ! i) = Arrival x \<and> time \<pi> (j - 1) - time \<pi> i \<le> m" by blast
qed

lemma blockp_tick:
  assumes j0: "0 < j" and t: "time \<pi> (j - 1) = time \<pi> j" and d: "does s a (evt (\<pi> ! j))"
    and v: "st \<pi> (j - 1) p = st \<pi> j p"
  shows "blockp M \<pi> (j - 1) p = blockp M \<pi> j p"
proof -
  have na: "evt (\<pi> ! j) \<noteq> Arrival z" for z using d by (auto simp: does_def)
  have fr: "fresh m z \<pi> (j - 1) \<longleftrightarrow> fresh m z \<pi> j" for m z by (rule fresh_tick[OF j0 t na])
  show ?thesis
  proof (cases p)
    case Nil
    with v show ?thesis by (simp add: blockp_def)
  next
    case (Cons f q)
    with v fr show ?thesis by (simp add: blockp_def split: option.splits)
  qed
qed

text \<open>The trace on which the evaluator computes: its length, times and events are those of the
  raw trace of the observations, and a value in one of its states is the value recorded in
  the observation.\<close>

lemma eval_trace_shape:
  fixes obs :: "observation list"
  assumes j: "j < length obs"
  shows "time (btrace M (raw_trace (erase_obs H obs))) j = time (raw_trace obs) j"
    and "evt (btrace M (raw_trace (erase_obs H obs)) ! j) = evt (raw_trace obs ! j)"
    and "st (btrace M (raw_trace (erase_obs H obs))) j p
           = (if hides H p then None else blockp M (raw_trace obs) j p)"
proof -
  have jr: "j < length (raw_trace obs)" using j by (simp add: length_raw_trace)
  show "time (btrace M (raw_trace (erase_obs H obs))) j = time (raw_trace obs) j"
    using erase_btrace(2)[OF j, of M H] btrace_time[OF jr, of M] by simp
  show "evt (btrace M (raw_trace (erase_obs H obs)) ! j) = evt (raw_trace obs ! j)"
    using erase_btrace(3)[OF j, of M H] btrace_evt[OF jr, of M] by simp
  show "st (btrace M (raw_trace (erase_obs H obs))) j p
          = (if hides H p then None else blockp M (raw_trace obs) j p)"
    using erase_btrace(1)[OF j, of M H p] btrace_st[OF jr, of M] by simp
qed

lemma eval_trace_value:
  fixes obs :: "observation list"
  assumes j: "j < length obs" and v: "st (btrace M (raw_trace (erase_obs H obs))) j p = Some w"
  shows "st (raw_trace obs) j p = Some w"
proof -
  from v eval_trace_shape(3)[OF j, of M H p] have "blockp M (raw_trace obs) j p = Some w"
    by (simp split: if_splits)
  then show ?thesis by (rule info_leD[OF blockp_le])
qed

lemma host_ticks_eval_trace:
  fixes obs :: "observation list"
  assumes ht: "host_ticks s a x (raw_trace obs)"
  shows "host_ticks s a x (btrace M (raw_trace (erase_obs H obs)))"
  unfolding host_ticks_def
proof (intro allI impI)
  let ?r = "raw_trace obs" and ?\<beta> = "btrace M (raw_trace (erase_obs H obs))"
  fix j assume "j < length ?\<beta>" and d\<beta>: "does s a (evt (?\<beta> ! j))"
  then have j: "j < length obs" by (simp add: length_raw_trace)
  then have jr: "j < length ?r" by (simp add: length_raw_trace)
  have d: "does s a (evt (?r ! j))" using d\<beta> eval_trace_shape(2)[OF j, of M H] by simp
  note h = host_ticksD[OF ht jr d]
  have j1: "j - 1 < length obs" using j by simp
  have "time ?\<beta> (j - 1) = time ?\<beta> j"
    using h(2) eval_trace_shape(1)[OF j, of M H] eval_trace_shape(1)[OF j1, of M H] by simp
  moreover have "\<not> does s a (evt (?\<beta> ! (j - 1)))"
    using h(3) eval_trace_shape(2)[OF j1, of M H] by simp
  moreover have "st ?\<beta> (j - 1) x = st ?\<beta> j x"
    using blockp_tick[OF h(1) h(2) d h(4), of M]
      eval_trace_shape(3)[OF j, of M H x] eval_trace_shape(3)[OF j1, of M H x] by simp
  ultimately show "0 < j \<and> time ?\<beta> (j - 1) = time ?\<beta> j \<and> \<not> does s a (evt (?\<beta> ! (j - 1)))
      \<and> st ?\<beta> (j - 1) x = st ?\<beta> j x" using h(1) by blast
qed

text \<open>The line of the monitor of a top-level prohibition in an accepted report.\<close>

lemma run_r_monitor_line:
  assumes ok: "LTypes None \<in> set (run_r T (Spec fs blk invs) obs)"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a c"
  shows "LMonitor (Suc i) (monitor_decisions s a c (T fs (raw_trace (erase_obs (hidden fs) obs))))
           \<in> set (run_r T (Spec fs blk invs) obs)"
proof -
  let ?\<pi> = "T fs (raw_trace (erase_obs (hidden fs) obs))"
  have "i \<in> set (prohibitions blk)" using i bi by (simp add: prohibitions_def)
  then have "monitor_line blk ?\<pi> i \<in> set (monitor_lines blk ?\<pi>)" by (simp add: monitor_lines_def)
  moreover have "monitor_line blk ?\<pi> i = LMonitor (Suc i) (monitor_decisions s a c ?\<pi>)"
    using bi by (simp add: monitor_line_def)
  ultimately show ?thesis unfolding run_r_accepted(5)[OF ok] by simp
qed

text \<open>The value of \<open>x\<close> at a tick and at its action, on the trace the evaluator reads: equal
  when the host recorded the tick with the time and the amount of the action, and equal
  when the amounts are equal and \<open>x\<close> is not under \<open>MAX_AGE\<close>, whatever the times.\<close>

lemma tick_eval_trace:
  fixes obs :: "observation list"
  assumes ht: "host_ticks s a x (raw_trace obs)"
    and j: "j < length obs" and d: "does s a (evt (raw_trace obs ! j))"
  shows "0 < j \<and> \<not> does s a (evt (raw_trace obs ! (j - 1)))
       \<and> st (btrace M (raw_trace (erase_obs H obs))) (j - 1) x = st (btrace M (raw_trace (erase_obs H obs))) j x"
proof -
  have jr: "j < length (raw_trace obs)" using j by (simp add: length_raw_trace)
  note h = host_ticksD[OF ht jr d]
  have j1: "j - 1 < length obs" using j by simp
  have "st (btrace M (raw_trace (erase_obs H obs))) (j - 1) x = st (btrace M (raw_trace (erase_obs H obs))) j x"
    using blockp_tick[OF h(1) h(2) d h(4), of M]
      eval_trace_shape(3)[OF j, of M H x] eval_trace_shape(3)[OF j1, of M H x] by simp
  with h(1) h(3) show ?thesis by blast
qed

lemma blockp_no_age:
  assumes "\<And>f q. p = f # q \<Longrightarrow> M f = None"
  shows "blockp M \<pi> j p = st \<pi> j p"
proof (cases p)
  case Nil
  then show ?thesis by (simp add: blockp_def)
next
  case (Cons f q)
  with assms[of f q] show ?thesis by (simp add: blockp_def)
qed

lemma tick_eval_trace_no_age:
  fixes obs :: "observation list"
  assumes na: "\<And>f q. x = f # q \<Longrightarrow> M f = None"
    and j: "j < length obs" and v: "st (raw_trace obs) (j - 1) x = st (raw_trace obs) j x"
  shows "st (btrace M (raw_trace (erase_obs H obs))) (j - 1) x = st (btrace M (raw_trace (erase_obs H obs))) j x"
proof -
  have j1: "j - 1 < length obs" using j by simp
  show ?thesis
    using eval_trace_shape(3)[OF j, of M H x] eval_trace_shape(3)[OF j1, of M H x] v
    by (simp add: blockp_no_age[where M = M and p = x, OF na])
qed

text \<open>The limit in an accepted report, in the form from which the theorems below follow. The
  prohibition \<open>s MUST_NOT a WHEN lv < y\<close> is the element \<open>i\<close> of the block; \<open>y\<close> is the total
  with the candidate of \<open>x\<close> over the actions \<open>a\<close> of \<open>s\<close> in a sliding window of length \<open>W\<close>;
  the report is accepted and the monitor line of the prohibition has no decision to block.
  The limit \<open>lv\<close> is a number, at most \<open>l\<close>, in the state of every tick at which the monitor
  does not block (\<open>lim\<close>). Every action has an entry before it that is not such an action and
  in which, on the trace the evaluator reads, \<open>x\<close> has the value it has at the action (\<open>tk\<close>);
  the times need no assumption, an accepted report has them in order. The recorded amounts
  are not negative. Then the amounts recorded in the observations for the actions \<open>a\<close> of \<open>s\<close>
  with a time in \<open>[t, t + W]\<close> all are numbers, and their sum is at most \<open>l\<close>.\<close>

theorem run_d_spend_le:
  fixes obs :: "observation list" and \<Delta> :: dtable and fs :: "fdecl list"
  defines "\<beta> \<equiv> btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))"
  defines "\<delta> \<equiv> dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))"
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt lv (VName y))"
    and ok: "LTypes None \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
    and mon: "\<And>ds. LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set ds. \<not> snd d"
    and lim: "\<And>j. 0 < j \<Longrightarrow> j < length obs \<Longrightarrow> \<not> blocks (ELt lv (VName y)) (st \<delta> (j - 1))
               \<Longrightarrow> \<exists>l'. evalV lv (st \<delta> (j - 1)) = Some (ANum l') \<and> l' \<le> l"
    and tk: "\<And>j. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j)) \<Longrightarrow>
               0 < j \<and> \<not> does s a (evt (raw_trace obs ! (j - 1))) \<and> st \<beta> (j - 1) x = st \<beta> j x"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof -
  let ?c = "ELt lv (VName y)"
  let ?r = "raw_trace obs"
  let ?O = "erase_obs (hidden fs) obs"
  let ?\<rho> = "raw_trace ?O"
  let ?\<beta> = "btrace (max_age fs) ?\<rho>"
  let ?\<delta> = "dtrace (dread num_of time_of ANum ABool \<Delta> raw) ?\<beta>"
  have \<delta>: "\<delta> = ?\<delta>" by (simp add: \<delta>_def dtr_def)
  have l\<beta>: "length ?\<beta> = length obs" by (simp add: length_raw_trace)
  have ok': "LTypes None \<in> set (run_r (dtr \<Delta>) (Spec fs blk invs) obs)" using ok by (simp add: run_d_dtr)
  have neO: "?O \<noteq> []" using run_r_accepted(2)[OF ok'] by (simp add: erase_obs_def)
  have "is_trace ?\<rho>" using run_r_accepted(1)[OF ok'] neO time_order_is_trace by blast
  then have tr\<beta>: "is_trace ?\<beta>" by (rule btrace_is_trace)
  have "LMonitor (Suc i) (monitor_decisions s a ?c (dtr \<Delta> fs ?\<rho>)) \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
    unfolding run_d_dtr by (rule run_r_monitor_line[OF ok' i bi])
  from mon[OF this] have nd: "\<forall>d \<in> set (monitor_decisions s a ?c ?\<delta>). \<not> snd d" by (simp add: dtr_def)
  have nb: "\<not> blocked_action s a ?c ?\<delta> j" for j
  proof
    assume "blocked_action s a ?c ?\<delta> j"
    then have "(j, True) \<in> set (monitor_decisions s a ?c ?\<delta>)" by (simp add: monitor_decisions_block)
    with nd show False by auto
  qed
  have dr: "does s a (evt (?r ! j))" if "j < length obs" "does s a (evt (?\<beta> ! j))" for j
    using that eval_trace_shape(2)[OF that(1), of "max_age fs" "hidden fs"] by simp
  have nn\<beta>: "0 \<le> q" if j: "j < length ?\<beta>" and d: "does s a (evt (?\<beta> ! j))"
    and b: "Option.bind (st ?\<beta> j x) num_of = Some q" for j q
  proof -
    have jo: "j < length obs" using j l\<beta> by simp
    have "st ?\<beta> j x = Some (ANum q)" using b by (simp add: bind_num_of)
    then have "st ?r j x = Some (ANum q)" by (rule eval_trace_value[OF jo])
    with dr[OF jo d] show ?thesis using nn[OF jo] by blast
  qed
  have ordA: "vless (ANum p) (ANum q) \<longleftrightarrow> p < q" for p q by simp
  let ?A\<beta> = "\<lambda>j. does s a (evt (?\<beta> ! j)) \<and> t \<le> time ?\<beta> j \<and> time ?\<beta> j \<le> t + W"
  let ?Ar = "\<lambda>j. does s a (evt (?r ! j)) \<and> t \<le> time ?r j \<and> time ?r j \<le> t + W"
  have "\<exists>q. ssum (map (\<lambda>j. Option.bind (st ?\<beta> j x) num_of) (filter ?A\<beta> [0..<length ?\<beta>])) = Some q \<and> q \<le> l"
  proof (rule sliding_spend_le[where \<Delta> = \<Delta> and y = y and nv = ANum and \<pi> = ?\<beta> and s = s and a = a
        and x = x and W = W and num = num_of and T = time_of and bv = ABool and l = l and t = t and lv = lv,
        OF y ordA nb _ _ _ l0])
    fix j assume j0: "0 < j" and j: "j < length ?\<beta>" and d: "does s a (evt (?\<beta> ! j))"
    have jo: "j < length obs" using j l\<beta> by simp
    have "\<not> blocks ?c (st ?\<delta> (j - 1))" by (rule not_blocked_actionD[OF nb j0 j d])
    then have "\<not> blocks ?c (st \<delta> (j - 1))" by (simp add: \<delta>)
    from lim[OF j0 jo this] show "\<exists>l'. evalV lv (st ?\<delta> (j - 1)) = Some (ANum l') \<and> l' \<le> l" by (simp add: \<delta>)
  next
    fix j assume j: "j < length ?\<beta>" and d: "does s a (evt (?\<beta> ! j))"
    have jo: "j < length obs" using j l\<beta> by simp
    have j1: "j - 1 < length obs" using jo by simp
    from tk[OF jo dr[OF jo d]] have j0: "0 < j" and ne: "\<not> does s a (evt (?r ! (j - 1)))"
      and sv: "st ?\<beta> (j - 1) x = st ?\<beta> j x" by (simp_all add: \<beta>_def)
    have "time ?\<beta> (j - 1) \<le> time ?\<beta> j" by (rule time_mono[OF tr\<beta> _ j]) simp
    moreover have "\<not> does s a (evt (?\<beta> ! (j - 1)))"
      using ne eval_trace_shape(2)[OF j1, of "max_age fs" "hidden fs"] by simp
    ultimately show "0 < j \<and> time ?\<beta> (j - 1) \<le> time ?\<beta> j \<and> \<not> does s a (evt (?\<beta> ! (j - 1)))
        \<and> st ?\<beta> (j - 1) x = st ?\<beta> j x" using j0 sv by blast
  next
    fix j q assume "j < length ?\<beta>" and "does s a (evt (?\<beta> ! j))"
      and "Option.bind (st ?\<beta> j x) num_of = Some q"
    then show "0 \<le> q" by (rule nn\<beta>)
  qed
  then obtain q where q: "ssum (map (\<lambda>j. Option.bind (st ?\<beta> j x) num_of) (filter ?A\<beta> [0..<length ?\<beta>])) = Some q"
    and ql: "q \<le> l" by blast
  have f: "filter ?A\<beta> [0..<length ?\<beta>] = filter ?Ar [0..<length obs]"
    unfolding l\<beta>
  proof (rule filter_cong[OF refl])
    fix j assume "j \<in> set [0..<length obs]"
    then have jo: "j < length obs" by simp
    show "?A\<beta> j = ?Ar j"
      using eval_trace_shape(1)[OF jo, of "max_age fs" "hidden fs"]
        eval_trace_shape(2)[OF jo, of "max_age fs" "hidden fs"] by simp
  qed
  have "ssum (map (\<lambda>j. Option.bind (st ?r j x) num_of) (filter ?Ar [0..<length obs])) = Some q"
  proof (rule ssum_map_mono[OF q[unfolded f]])
    fix j v assume "j \<in> set (filter ?Ar [0..<length obs])" and b: "Option.bind (st ?\<beta> j x) num_of = Some v"
    then have jo: "j < length obs" by simp
    have "st ?\<beta> j x = Some (ANum v)" using b by (simp add: bind_num_of)
    then have "st ?r j x = Some (ANum v)" by (rule eval_trace_value[OF jo])
    then show "Option.bind (st ?r j x) num_of = Some v" by simp
  qed
  with ql show ?thesis by blast
qed

text \<open>A limit read from a factor \<open>lm\<close> that is not a derived name, when every value recorded for
  it in the observations is a number, at most \<open>l\<close>: at a tick where the monitor does not
  block, the limit is such a number. Where the limit is absent or stale the comparison is
  undefined and the monitor blocks.\<close>

lemma factor_limit:
  fixes obs :: "observation list"
  assumes lm: "\<Delta> lm = None"
    and lims: "\<And>j v. j < length obs \<Longrightarrow> st (raw_trace obs) j lm = Some v \<Longrightarrow> \<exists>l'. v = ANum l' \<and> l' \<le> l"
    and j: "j < length obs"
    and nb: "\<not> blocks (ELt (VName lm) (VName y)) (st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) (j - 1))"
  shows "\<exists>l'. evalV (VName lm) (st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) (j - 1)) = Some (ANum l')
          \<and> l' \<le> l"
proof -
  let ?\<rho> = "raw_trace (erase_obs (hidden fs) obs)"
  let ?\<delta> = "dtr \<Delta> fs ?\<rho>"
  have j1: "j - 1 < length obs" using j by simp
  then have j1\<rho>: "j - 1 < length ?\<rho>" by (simp add: length_raw_trace)
  from nb have e: "eval (ELt (VName lm) (VName y)) (st ?\<delta> (j - 1)) = Some False" by (simp add: blocks_def)
  then obtain v where v: "st ?\<delta> (j - 1) lm = Some v" by (cases "st ?\<delta> (j - 1) lm") auto
  then have "blockp (max_age fs) ?\<rho> (j - 1) lm = Some v" using lm j1\<rho> by (simp add: dtr_plain)
  then have "st (btrace (max_age fs) ?\<rho>) (j - 1) lm = Some v" using j1\<rho> by (simp add: btrace_st)
  then have "st (raw_trace obs) (j - 1) lm = Some v" by (rule eval_trace_value[OF j1])
  from lims[OF j1 this] obtain l' where "v = ANum l'" and "l' \<le> l" by blast
  with v show ?thesis by simp
qed

text \<open>The end-to-end theorem for the report of the evaluator with derived factors. The
  specification has, as its element \<open>i\<close>, the prohibition \<open>s MUST_NOT a WHEN l < y\<close>, and \<open>y\<close> is
  declared as the total with the candidate of \<open>x\<close> over the actions \<open>a\<close> of \<open>s\<close> in a sliding
  window of length \<open>W\<close>. The report on the observations is accepted (it has the line
  \<open>LTypes None\<close>: no rejection for the order of the times, the activation, the block or the
  types), and the monitor line of the prohibition has no decision to block. The host
  recorded its ticks (\<open>host_ticks\<close> on the raw trace of the observations), the recorded
  amounts of the actions are not negative, and neither is the limit. Then for every \<open>t\<close>, the
  amounts recorded in the observations for the actions \<open>a\<close> of \<open>s\<close> with a time in \<open>[t, t + W]\<close>
  all are numbers, and their sum is at most \<open>l\<close>.\<close>

theorem run_d_allowed_spend_le:
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt (VConst (ANum l)) (VName y))"
    and ok: "LTypes None \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
    and mon: "\<And>ds. LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set ds. \<not> snd d"
    and ht: "host_ticks s a x (raw_trace obs)"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof (rule run_d_spend_le[where \<Delta> = \<Delta> and y = y and i = i and blk = blk and fs = fs and invs = invs
      and obs = obs and s = s and a = a and x = x and W = W and l = l and t = t and lv = "VConst (ANum l)",
      OF y i bi ok _ _ _ _ l0])
  fix ds assume "LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
  then show "\<forall>d \<in> set ds. \<not> snd d" by (rule mon)
next
  fix j
  show "\<exists>l'. evalV (VConst (ANum l)) (st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) (j - 1)) = Some (ANum l')
          \<and> l' \<le> l" by simp
next
  fix j assume "j < length obs" and "does s a (evt (raw_trace obs ! j))"
  then show "0 < j \<and> \<not> does s a (evt (raw_trace obs ! (j - 1)))
       \<and> st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) (j - 1) x
           = st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) j x"
    by (rule tick_eval_trace[OF ht])
next
  fix j q assume "j < length obs" and "does s a (evt (raw_trace obs ! j))"
    and "st (raw_trace obs) j x = Some (ANum q)"
  then show "0 \<le> q" by (rule nn)
qed

text \<open>The same with the limit read from a factor, as in \<open>agent MUST_NOT pay WHEN daily_limit <
  day_total\<close>. The name \<open>lm\<close> of the limit is not a derived name, and every value recorded for it
  in the observations is a number, at most \<open>l\<close>.\<close>

theorem run_d_allowed_spend_le_factor:
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))" and lm: "\<Delta> lm = None"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt (VName lm) (VName y))"
    and ok: "LTypes None \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
    and mon: "\<And>ds. LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set ds. \<not> snd d"
    and lims: "\<And>j v. j < length obs \<Longrightarrow> st (raw_trace obs) j lm = Some v \<Longrightarrow> \<exists>l'. v = ANum l' \<and> l' \<le> l"
    and ht: "host_ticks s a x (raw_trace obs)"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof (rule run_d_spend_le[where \<Delta> = \<Delta> and y = y and i = i and blk = blk and fs = fs and invs = invs
      and obs = obs and s = s and a = a and x = x and W = W and l = l and t = t and lv = "VName lm",
      OF y i bi ok _ _ _ _ l0])
  fix ds assume "LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
  then show "\<forall>d \<in> set ds. \<not> snd d" by (rule mon)
next
  fix j assume "0 < j" and j: "j < length obs"
    and nb: "\<not> blocks (ELt (VName lm) (VName y)) (st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) (j - 1))"
  show "\<exists>l'. evalV (VName lm) (st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) (j - 1)) = Some (ANum l')
          \<and> l' \<le> l"
    by (rule factor_limit[where \<Delta> = \<Delta> and lm = lm and obs = obs and l = l, OF lm _ j nb]) (rule lims)
next
  fix j assume "j < length obs" and "does s a (evt (raw_trace obs ! j))"
  then show "0 < j \<and> \<not> does s a (evt (raw_trace obs ! (j - 1)))
       \<and> st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) (j - 1) x
           = st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) j x"
    by (rule tick_eval_trace[OF ht])
next
  fix j q assume "j < length obs" and "does s a (evt (raw_trace obs ! j))"
    and "st (raw_trace obs) j x = Some (ANum q)"
  then show "0 \<le> q" by (rule nn)
qed

text \<open>The same for an action that is recorded later than its tick, as a host records an action
  that was executed after the second of its decision (parser/triel_host.py, \<open>execution_time\<close>):
  the entry before an action is not such an action and has its amount, but not necessarily
  its time. The amount is not under \<open>MAX_AGE\<close>, so that it cannot go stale between the tick and
  the action. The limit is read from a factor, as above.\<close>

theorem run_d_allowed_spend_le_late:
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))" and lm: "\<Delta> lm = None"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt (VName lm) (VName y))"
    and ok: "LTypes None \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
    and mon: "\<And>ds. LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set ds. \<not> snd d"
    and lims: "\<And>j v. j < length obs \<Longrightarrow> st (raw_trace obs) j lm = Some v \<Longrightarrow> \<exists>l'. v = ANum l' \<and> l' \<le> l"
    and tk: "\<And>j. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j)) \<Longrightarrow>
               0 < j \<and> \<not> does s a (evt (raw_trace obs ! (j - 1)))
               \<and> st (raw_trace obs) (j - 1) x = st (raw_trace obs) j x"
    and na: "\<And>f q. x = f # q \<Longrightarrow> max_age fs f = None"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof (rule run_d_spend_le[where \<Delta> = \<Delta> and y = y and i = i and blk = blk and fs = fs and invs = invs
      and obs = obs and s = s and a = a and x = x and W = W and l = l and t = t and lv = "VName lm",
      OF y i bi ok _ _ _ _ l0])
  fix ds assume "LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) obs)"
  then show "\<forall>d \<in> set ds. \<not> snd d" by (rule mon)
next
  fix j assume "0 < j" and j: "j < length obs"
    and nb: "\<not> blocks (ELt (VName lm) (VName y)) (st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) (j - 1))"
  show "\<exists>l'. evalV (VName lm) (st (dtr \<Delta> fs (raw_trace (erase_obs (hidden fs) obs))) (j - 1)) = Some (ANum l')
          \<and> l' \<le> l"
    by (rule factor_limit[where \<Delta> = \<Delta> and lm = lm and obs = obs and l = l, OF lm _ j nb]) (rule lims)
next
  fix j assume j: "j < length obs" and d: "does s a (evt (raw_trace obs ! j))"
  from tk[OF j d] have j0: "0 < j" and ne: "\<not> does s a (evt (raw_trace obs ! (j - 1)))"
    and v: "st (raw_trace obs) (j - 1) x = st (raw_trace obs) j x" by blast+
  have "st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) (j - 1) x
          = st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) j x"
    by (rule tick_eval_trace_no_age[where M = "max_age fs" and x = x, OF na j v])
  with j0 ne show "0 < j \<and> \<not> does s a (evt (raw_trace obs ! (j - 1)))
       \<and> st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) (j - 1) x
           = st (btrace (max_age fs) (raw_trace (erase_obs (hidden fs) obs))) j x" by blast
next
  fix j q assume "j < length obs" and "does s a (evt (raw_trace obs ! j))"
    and "st (raw_trace obs) j x = Some (ANum q)"
  then show "0 \<le> q" by (rule nn)
qed

section \<open>The evaluator that removes the derived names\<close>

text \<open>\<open>D\<close> is a list of names of factors. The evaluator removes them from the data of every
  observation before it does anything else, as the evaluator of the core removes the hidden
  factors (\<open>erase_obs\<close>, TRIEL_Exec), and then computes as \<open>run_d \<Delta>\<close>. Nothing is assumed
  about \<open>D\<close> and \<open>\<Delta>\<close> here; the exported evaluator \<open>run_xe\<close> below takes for \<open>D\<close> the names
  of its table.\<close>

definition run_e :: "name list \<Rightarrow> dtable \<Rightarrow> spec \<Rightarrow> observation list \<Rightarrow> line list" where
  "run_e D \<Delta> sp obs = run_d \<Delta> sp (erase_obs D obs)"

text \<open>What is sent under the names of \<open>D\<close> changes nothing, with no condition on the table and
  no declaration in the specification.\<close>

theorem run_e_sent_ignored:
  assumes "erase_obs D obs = erase_obs D obs'"
  shows "run_e D \<Delta> sp obs = run_e D \<Delta> sp obs'"
  using assms by (simp add: run_e_def)

text \<open>Finality and more data, in the statements of \<open>run_final\<close> and \<open>run_data_mono\<close> of
  TRIEL_Exec with \<open>run_e D \<Delta>\<close> in place of \<open>run\<close>.\<close>

lemma erase_obs_append: "erase_obs D (obs @ more) = erase_obs D obs @ erase_obs D more"
  by (simp add: erase_obs_def)

theorem run_e_final:
  assumes i: "i < length (run_e D \<Delta> sp obs)" and dec: "decided (run_e D \<Delta> sp obs ! i)"
  shows "same_verdict (run_e D \<Delta> sp obs ! i) (run_e D \<Delta> sp (obs @ more) ! i)
         \<or> (\<exists>j. run_e D \<Delta> sp (obs @ more) = [LTimeOrder j])
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_e D \<Delta> sp (obs @ more)))"
  using run_d_final[of i \<Delta> sp "erase_obs D obs" "erase_obs D more"] i dec
  by (simp add: run_e_def erase_obs_append)

theorem run_e_data_mono:
  assumes pf: "present_free_spec sp" and le: "obs_le obs obs'"
    and ok: "LTypes None \<in> set (run_e D \<Delta> sp obs)" and i: "i < length (run_e D \<Delta> sp obs)"
  shows "(length (run_e D \<Delta> sp obs') = length (run_e D \<Delta> sp obs)
            \<and> line_refines (run_e D \<Delta> sp obs ! i) (run_e D \<Delta> sp obs' ! i))
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_e D \<Delta> sp obs'))"
  using run_d_data_mono[OF pf erase_obs_le[OF le, of D], of \<Delta> i] ok i by (simp add: run_e_def)

text \<open>Noninterference for the hidden factors of the specification: the two removals commute.\<close>

lemma erase_comm: "erase H (erase D d) = erase D (erase H d)"
  by (cases d) (auto intro!: fmap_ext)

lemma erase_obs_comm: "erase_obs H (erase_obs D obs) = erase_obs D (erase_obs H obs)"
  by (induction obs) (auto simp: erase_obs_def erase_comm split: prod.splits)

theorem run_e_noninterference:
  assumes "erase_obs (hidden fs) obs = erase_obs (hidden fs) obs'"
  shows "run_e D \<Delta> (Spec fs blk invs) obs = run_e D \<Delta> (Spec fs blk invs) obs'"
  unfolding run_e_def
proof (rule run_d_noninterference)
  show "erase_obs (hidden fs) (erase_obs D obs) = erase_obs (hidden fs) (erase_obs D obs')"
    using assms by (simp add: erase_obs_comm)
qed

text \<open>With no name to remove and no derived name, the evaluator of the core.\<close>

lemma erase_nil: "erase [] d = d"
  by (cases d) (auto intro!: fmap_ext)

lemma erase_obs_nil: "erase_obs [] obs = obs"
  by (induction obs) (auto simp: erase_obs_def erase_nil)

theorem run_e_conservative: "run_e [] Map.empty = run"
  by (intro ext) (simp add: run_e_def erase_obs_nil run_d_conservative)

section \<open>The observations before and after the removal\<close>

text \<open>The removal keeps the length, the times and the events of the observations. A complex
  name that starts with a name of \<open>D\<close> has no value afterwards, every other complex name keeps
  its value (\<open>erase_st\<close>, \<open>erase_time_evt\<close> of TRIEL_Exec). So an assumption on the recorded
  observations that compares the values of one name at two entries, or bounds the values of a
  name, carries over to the observations after the removal; and a strict sum that has a value
  after the removal has the same value on the recorded observations.\<close>

lemma host_ticks_erase:
  fixes obs :: "observation list"
  assumes ht: "host_ticks s a x (raw_trace obs)"
  shows "host_ticks s a x (raw_trace (erase_obs D obs))"
  unfolding host_ticks_def
proof (intro allI impI)
  fix j assume jl: "j < length (raw_trace (erase_obs D obs))"
    and d: "does s a (evt (raw_trace (erase_obs D obs) ! j))"
  from jl have j: "j < length obs" by (simp add: length_raw_trace)
  then have jr: "j < length (raw_trace obs)" by (simp add: length_raw_trace)
  have j1: "j - 1 < length obs" using j by simp
  have dr: "does s a (evt (raw_trace obs ! j))" using d erase_time_evt(2)[OF j, of D] by simp
  note h = host_ticksD[OF ht jr dr]
  have "time (raw_trace (erase_obs D obs)) (j - 1) = time (raw_trace (erase_obs D obs)) j"
    using h(2) erase_time_evt(1)[OF j, of D] erase_time_evt(1)[OF j1, of D] by simp
  moreover have "\<not> does s a (evt (raw_trace (erase_obs D obs) ! (j - 1)))"
    using h(3) erase_time_evt(2)[OF j1, of D] by simp
  moreover have "st (raw_trace (erase_obs D obs)) (j - 1) x = st (raw_trace (erase_obs D obs)) j x"
    using h(4) erase_st[OF j, of D x] erase_st[OF j1, of D x] by simp
  ultimately show "0 < j \<and> time (raw_trace (erase_obs D obs)) (j - 1) = time (raw_trace (erase_obs D obs)) j
      \<and> \<not> does s a (evt (raw_trace (erase_obs D obs) ! (j - 1)))
      \<and> st (raw_trace (erase_obs D obs)) (j - 1) x = st (raw_trace (erase_obs D obs)) j x"
    using h(1) by blast
qed

lemma erased_value:
  fixes obs :: "observation list"
  assumes "j < length obs" and "st (raw_trace (erase_obs D obs)) j p = Some v"
  shows "st (raw_trace obs) j p = Some v"
  using assms erase_st[of j obs D p] by (simp split: if_splits)

lemma erased_sum_recorded:
  fixes obs :: "observation list"
  assumes "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace (erase_obs D obs)) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace (erase_obs D obs) ! j))
                           \<and> t \<le> time (raw_trace (erase_obs D obs)) j
                           \<and> time (raw_trace (erase_obs D obs)) j \<le> t + W)
                   [0..<length (erase_obs D obs)])) = Some q
           \<and> q \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof -
  let ?e = "raw_trace (erase_obs D obs)" and ?r = "raw_trace obs"
  let ?Ae = "\<lambda>j. does s a (evt (?e ! j)) \<and> t \<le> time ?e j \<and> time ?e j \<le> t + W"
  let ?Ar = "\<lambda>j. does s a (evt (?r ! j)) \<and> t \<le> time ?r j \<and> time ?r j \<le> t + W"
  from assms obtain q where q: "ssum (map (\<lambda>j. Option.bind (st ?e j x) num_of)
      (filter ?Ae [0..<length (erase_obs D obs)])) = Some q" and ql: "q \<le> l" by blast
  have f: "filter ?Ae [0..<length (erase_obs D obs)] = filter ?Ar [0..<length obs]"
    unfolding length_erase_obs
  proof (rule filter_cong[OF refl])
    fix j assume "j \<in> set [0..<length obs]"
    then have j: "j < length obs" by simp
    show "?Ae j = ?Ar j" using erase_time_evt[OF j, of D] by simp
  qed
  have "ssum (map (\<lambda>j. Option.bind (st ?r j x) num_of) (filter ?Ar [0..<length obs])) = Some q"
  proof (rule ssum_map_mono[OF q[unfolded f]])
    fix j v assume "j \<in> set (filter ?Ar [0..<length obs])"
      and b: "Option.bind (st ?e j x) num_of = Some v"
    then have j: "j < length obs" by simp
    have "st ?e j x = Some (ANum v)" using b by (simp add: bind_num_of)
    then have "st ?r j x = Some (ANum v)" by (rule erased_value[OF j])
    then show "Option.bind (st ?r j x) num_of = Some v" by simp
  qed
  with ql show ?thesis by blast
qed

section \<open>The limit in the report of \<open>run_e\<close>\<close>

text \<open>The three theorems above on the report of \<open>run_d\<close>, for \<open>run_e\<close>. The report is
  the report of \<open>run_e D \<Delta>\<close> on the observations \<open>obs\<close> as the host recorded them. Every
  assumption on the observations (\<open>host_ticks\<close>, the tick before an action, the recorded
  values of the limit, the amounts that are not negative) and the conclusion are about \<open>obs\<close>
  itself, before the names of \<open>D\<close> are removed. No assumption mentions \<open>D\<close>: the theorems hold
  for every list \<open>D\<close>, in particular for the names of the table. No assumption speaks of a
  sum over an interval.

  The limit is a constant, and the host recorded a tick with the time and the amount of every
  action (\<open>host_ticks\<close>).\<close>

theorem run_e_allowed_spend_le:
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt (VConst (ANum l)) (VName y))"
    and ok: "LTypes None \<in> set (run_e D \<Delta> (Spec fs blk invs) obs)"
    and mon: "\<And>ds. LMonitor (Suc i) ds \<in> set (run_e D \<Delta> (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set ds. \<not> snd d"
    and ht: "host_ticks s a x (raw_trace obs)"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof (rule erased_sum_recorded[where D = D],
    rule run_d_allowed_spend_le[where \<Delta> = \<Delta> and y = y and i = i and blk = blk and fs = fs and invs = invs
      and obs = "erase_obs D obs" and s = s and a = a and x = x and W = W and l = l and t = t,
      OF y i bi ok[unfolded run_e_def] _ host_ticks_erase[OF ht] _ l0])
  fix ds assume "LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) (erase_obs D obs))"
  then show "\<forall>d \<in> set ds. \<not> snd d" using mon[of ds] by (simp add: run_e_def)
next
  fix j q assume j: "j < length (erase_obs D obs)"
    and d: "does s a (evt (raw_trace (erase_obs D obs) ! j))"
    and v: "st (raw_trace (erase_obs D obs)) j x = Some (ANum q)"
  from j have jo: "j < length obs" by simp
  show "0 \<le> q"
    using nn[OF jo _ erased_value[OF jo v]] d erase_time_evt(2)[OF jo, of D] by simp
qed

text \<open>The limit is read from a factor \<open>lm\<close> that is not a derived name, and every value recorded
  for it is a number, at most \<open>l\<close>.\<close>

theorem run_e_allowed_spend_le_factor:
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))" and lm: "\<Delta> lm = None"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt (VName lm) (VName y))"
    and ok: "LTypes None \<in> set (run_e D \<Delta> (Spec fs blk invs) obs)"
    and mon: "\<And>ds. LMonitor (Suc i) ds \<in> set (run_e D \<Delta> (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set ds. \<not> snd d"
    and lims: "\<And>j v. j < length obs \<Longrightarrow> st (raw_trace obs) j lm = Some v \<Longrightarrow> \<exists>l'. v = ANum l' \<and> l' \<le> l"
    and ht: "host_ticks s a x (raw_trace obs)"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof (rule erased_sum_recorded[where D = D],
    rule run_d_allowed_spend_le_factor[where \<Delta> = \<Delta> and y = y and i = i and blk = blk and fs = fs
      and invs = invs and obs = "erase_obs D obs" and s = s and a = a and x = x and W = W and l = l
      and t = t and lm = lm,
      OF y lm i bi ok[unfolded run_e_def] _ _ host_ticks_erase[OF ht] _ l0])
  fix ds assume "LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) (erase_obs D obs))"
  then show "\<forall>d \<in> set ds. \<not> snd d" using mon[of ds] by (simp add: run_e_def)
next
  fix j v assume j: "j < length (erase_obs D obs)" and v: "st (raw_trace (erase_obs D obs)) j lm = Some v"
  from j have jo: "j < length obs" by simp
  show "\<exists>l'. v = ANum l' \<and> l' \<le> l" by (rule lims[OF jo erased_value[OF jo v]])
next
  fix j q assume j: "j < length (erase_obs D obs)"
    and d: "does s a (evt (raw_trace (erase_obs D obs) ! j))"
    and v: "st (raw_trace (erase_obs D obs)) j x = Some (ANum q)"
  from j have jo: "j < length obs" by simp
  show "0 \<le> q"
    using nn[OF jo _ erased_value[OF jo v]] d erase_time_evt(2)[OF jo, of D] by simp
qed

text \<open>An action is recorded later than its tick, as a host records an action that was executed
  after the second of its decision: the entry before an action is not such an action and
  gives \<open>x\<close> the value it has at the action, whatever its time. The amount is not under
  \<open>MAX_AGE\<close>. The limit is read from a factor, as above.\<close>

theorem run_e_allowed_spend_le_late:
  assumes y: "\<Delta> y = Some (DTot x (sliding W) (does s a))" and lm: "\<Delta> lm = None"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt (VName lm) (VName y))"
    and ok: "LTypes None \<in> set (run_e D \<Delta> (Spec fs blk invs) obs)"
    and mon: "\<And>ds. LMonitor (Suc i) ds \<in> set (run_e D \<Delta> (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set ds. \<not> snd d"
    and lims: "\<And>j v. j < length obs \<Longrightarrow> st (raw_trace obs) j lm = Some v \<Longrightarrow> \<exists>l'. v = ANum l' \<and> l' \<le> l"
    and tk: "\<And>j. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j)) \<Longrightarrow>
               0 < j \<and> \<not> does s a (evt (raw_trace obs ! (j - 1)))
               \<and> st (raw_trace obs) (j - 1) x = st (raw_trace obs) j x"
    and na: "\<And>f q. x = f # q \<Longrightarrow> max_age fs f = None"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
proof (rule erased_sum_recorded[where D = D],
    rule run_d_allowed_spend_le_late[where \<Delta> = \<Delta> and y = y and i = i and blk = blk and fs = fs
      and invs = invs and obs = "erase_obs D obs" and s = s and a = a and x = x and W = W and l = l
      and t = t and lm = lm,
      OF y lm i bi ok[unfolded run_e_def] _ _ _ na _ l0])
  fix ds assume "LMonitor (Suc i) ds \<in> set (run_d \<Delta> (Spec fs blk invs) (erase_obs D obs))"
  then show "\<forall>d \<in> set ds. \<not> snd d" using mon[of ds] by (simp add: run_e_def)
next
  fix j v assume j: "j < length (erase_obs D obs)" and v: "st (raw_trace (erase_obs D obs)) j lm = Some v"
  from j have jo: "j < length obs" by simp
  show "\<exists>l'. v = ANum l' \<and> l' \<le> l" by (rule lims[OF jo erased_value[OF jo v]])
next
  fix j assume j: "j < length (erase_obs D obs)"
    and d: "does s a (evt (raw_trace (erase_obs D obs) ! j))"
  from j have jo: "j < length obs" by simp
  have j1: "j - 1 < length obs" using jo by simp
  have dr: "does s a (evt (raw_trace obs ! j))" using d erase_time_evt(2)[OF jo, of D] by simp
  from tk[OF jo dr] have j0: "0 < j" and ne: "\<not> does s a (evt (raw_trace obs ! (j - 1)))"
    and v: "st (raw_trace obs) (j - 1) x = st (raw_trace obs) j x" by blast+
  have "\<not> does s a (evt (raw_trace (erase_obs D obs) ! (j - 1)))"
    using ne erase_time_evt(2)[OF j1, of D] by simp
  moreover have "st (raw_trace (erase_obs D obs)) (j - 1) x = st (raw_trace (erase_obs D obs)) j x"
    using v erase_st[OF jo, of D x] erase_st[OF j1, of D x] by simp
  ultimately show "0 < j \<and> \<not> does s a (evt (raw_trace (erase_obs D obs) ! (j - 1)))
      \<and> st (raw_trace (erase_obs D obs)) (j - 1) x = st (raw_trace (erase_obs D obs)) j x"
    using j0 by blast
next
  fix j q assume j: "j < length (erase_obs D obs)"
    and d: "does s a (evt (raw_trace (erase_obs D obs) ! j))"
    and v: "st (raw_trace (erase_obs D obs)) j x = Some (ANum q)"
  from j have jo: "j < length obs" by simp
  show "0 \<le> q"
    using nn[OF jo _ erased_value[OF jo v]] d erase_time_evt(2)[OF jo, of D] by simp
qed


section \<open>The table of first order and the exported evaluator\<close>

text \<open>The table of a specification as a host can give it to the exported evaluator. A window is
  sliding or calendar; an event that fills or anchors a window is an action of a subject
  (matched as \<open>does\<close> matches it: subject, action name and arguments) or the arrival of a
  factor. A derived factor is a factor: its name is the name of a factor, and the derived
  complex name of the pair \<open>(y, d)\<close> of the table is \<open>[y]\<close>.\<close>

datatype wspec = WSliding int | WCalendar int int

datatype evspec = EvAct name act | EvArrive path

datatype dspec =
    XSum path wspec evspec
  | XTot path wspec evspec
  | XCnt wspec evspec
  | XRecent evspec int
  | XRunning evspec int
  | XOver evspec int
  | XSince evspec evspec int
  | XPast path int

fun wrel :: "wspec \<Rightarrow> int \<Rightarrow> int \<Rightarrow> bool" where
  "wrel (WSliding W) = sliding W"
| "wrel (WCalendar P \<phi>) = calendar P \<phi>"

fun evp :: "evspec \<Rightarrow> cevent \<Rightarrow> bool" where
  "evp (EvAct s a) = does s a"
| "evp (EvArrive x) = (\<lambda>e. e = Arrival x)"

fun dfac :: "dspec \<Rightarrow> (path, name, act) dfactor" where
  "dfac (XSum x w e) = DSum x (wrel w) (evp e)"
| "dfac (XTot x w e) = DTot x (wrel w) (evp e)"
| "dfac (XCnt w e) = DCnt (wrel w) (evp e)"
| "dfac (XRecent e k) = DRecent (evp e) k"
| "dfac (XRunning e k) = DRunning (evp e) k"
| "dfac (XOver e k) = DOver (evp e) k"
| "dfac (XSince e r k) = DSince (evp e) (evp r) k"
| "dfac (XPast x k) = DPast x k"

fun dtab :: "(name \<times> dspec) list \<Rightarrow> dtable" where
  "dtab ds [y] = map_option dfac (map_of ds y)"
| "dtab ds p = None"

text \<open>The exported evaluator: \<open>run_e\<close> at the table that the list denotes, with the names of
  the table removed from the data of every observation.\<close>

definition run_xe :: "(name \<times> dspec) list \<Rightarrow> spec \<Rightarrow> observation list \<Rightarrow> line list" where
  "run_xe ds = run_e (map fst ds) (dtab ds)"

text \<open>Every function of the derived reading is given by equations that can be executed,
  except \<open>occurred_within\<close>, whose definition quantifies over the entries up to the current
  one; it gets the equation that \<open>fresh\<close> has (\<open>fresh_code\<close>).\<close>

lemma occurred_within_bounded [code]:
  "occurred_within E k \<pi> j = (\<exists>i \<in> set [0..<Suc j]. E (evt (\<pi> ! i)) \<and> time \<pi> j - time \<pi> i \<le> k)"
  unfolding occurred_within_def set_upt Bex_def atLeastLessThan_iff by (simp add: less_Suc_eq_le)

text \<open>The theorems of \<open>run_xe\<close> are those of \<open>run_e\<close>.\<close>

theorem run_xe_final:
  assumes "i < length (run_xe ds sp obs)" and "decided (run_xe ds sp obs ! i)"
  shows "same_verdict (run_xe ds sp obs ! i) (run_xe ds sp (obs @ more) ! i)
         \<or> (\<exists>j. run_xe ds sp (obs @ more) = [LTimeOrder j])
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_xe ds sp (obs @ more)))"
  using assms unfolding run_xe_def by (rule run_e_final)

theorem run_xe_data_mono:
  assumes "present_free_spec sp" and "obs_le obs obs'"
    and "LTypes None \<in> set (run_xe ds sp obs)" and "i < length (run_xe ds sp obs)"
  shows "(length (run_xe ds sp obs') = length (run_xe ds sp obs)
            \<and> line_refines (run_xe ds sp obs ! i) (run_xe ds sp obs' ! i))
         \<or> (\<exists>e. LTypes (Some e) \<in> set (run_xe ds sp obs'))"
  using assms unfolding run_xe_def by (rule run_e_data_mono)

text \<open>With the empty table the exported evaluator is the evaluator \<open>run\<close>: a specification
  without derived factors gets the report it gets today.\<close>

theorem run_xe_conservative: "run_xe [] = run"
proof -
  have "dtab [] = Map.empty"
  proof
    fix p :: path
    show "dtab [] p = Map.empty p" by (cases "([] :: (name \<times> dspec) list, p)" rule: dtab.cases) simp_all
  qed
  then show ?thesis by (simp add: run_xe_def run_e_conservative)
qed

theorem run_xe_noninterference:
  assumes "erase_obs (hidden fs) obs = erase_obs (hidden fs) obs'"
  shows "run_xe ds (Spec fs blk invs) obs = run_xe ds (Spec fs blk invs) obs'"
  unfolding run_xe_def by (rule run_e_noninterference[OF assms])

theorem run_xe_sent_ignored:
  assumes "erase_obs (map fst ds) obs = erase_obs (map fst ds) obs'"
  shows "run_xe ds sp obs = run_xe ds sp obs'"
  unfolding run_xe_def by (rule run_e_sent_ignored[OF assms])

theorem run_xe_allowed_spend_le:
  assumes y: "map_of ds y = Some (XTot x (WSliding W) (EvAct s a))"
    and i: "i < length blk" and bi: "blk ! i = SMustNot s a (ELt (VConst (ANum l)) (VName [y]))"
    and ok: "LTypes None \<in> set (run_xe ds (Spec fs blk invs) obs)"
    and mon: "\<And>es. LMonitor (Suc i) es \<in> set (run_xe ds (Spec fs blk invs) obs) \<Longrightarrow> \<forall>d \<in> set es. \<not> snd d"
    and ht: "host_ticks s a x (raw_trace obs)"
    and nn: "\<And>j q. j < length obs \<Longrightarrow> does s a (evt (raw_trace obs ! j))
               \<Longrightarrow> st (raw_trace obs) j x = Some (ANum q) \<Longrightarrow> 0 \<le> q"
    and l0: "0 \<le> l"
  shows "\<exists>q. ssum (map (\<lambda>j. Option.bind (st (raw_trace obs) j x) num_of)
                (filter (\<lambda>j. does s a (evt (raw_trace obs ! j))
                           \<and> t \<le> time (raw_trace obs) j \<and> time (raw_trace obs) j \<le> t + W)
                   [0..<length obs])) = Some q
           \<and> q \<le> l"
  using run_e_allowed_spend_le[where \<Delta> = "dtab ds" and D = "map fst ds" and y = "[y]", OF _ i bi
      ok[unfolded run_xe_def] mon[unfolded run_xe_def] ht nn l0] y
  by simp


section \<open>Code equations for long traces\<close>

text \<open>The definitions of \<open>btrace\<close> (\<open>TRIEL_Exec\<close>) and of the derived factors read the
  entries of a trace by their index, from the head of the list, and a derived value at an entry is computed again, from the whole trace up to the
  entry, every time a condition reads the state of that entry. The code of the exported
  evaluator is that of two code equations instead, each proved equal to the definition for
  every argument: \<open>btrace_xscan\<close> for the blocked trace and \<open>run_xe_xtrace\<close> for the evaluator
  with derived factors. Both read the trace from left to right, once for the blocked trace and
  once for each derived factor; a step is not of constant cost. \<open>xscan f g c \<pi>\<close>
  carries a value along the entries of \<open>\<pi>\<close>, starting from \<open>c\<close>, updates it with \<open>f\<close> at every
  entry and gives at every entry \<open>g\<close> of the updated value and the entry.\<close>

fun xscan :: "('c \<Rightarrow> 'e \<Rightarrow> 'c) \<Rightarrow> ('c \<Rightarrow> 'e \<Rightarrow> 'r) \<Rightarrow> 'c \<Rightarrow> 'e list \<Rightarrow> 'r list" where
  "xscan f g c [] = []"
| "xscan f g c (e # es) = (let c' = f c e in g c' e # xscan f g c' es)"

lemma xscan_length [simp]: "length (xscan f g c es) = length es"
  by (induction es arbitrary: c) (simp_all add: Let_def)

lemma xscan_nth:
  "j < length es \<Longrightarrow> xscan f g c es ! j = g (fold (\<lambda>e c. f c e) (take (Suc j) es) c) (es ! j)"
proof (induction es arbitrary: c j)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  then show ?case by (cases j) (simp_all add: Let_def)
qed

text \<open>The value carried to entry \<open>j\<close> is that of the prefix of the trace up to \<open>j\<close>; an
  existential over the indices up to \<open>j\<close>, and a window of indices read at the entries, are the
  same over the elements of the prefix.\<close>

lemma ex_set_take:
  assumes n: "n \<le> length xs"
  shows "(\<exists>e \<in> set (take n xs). P e) \<longleftrightarrow> (\<exists>i < n. P (xs ! i))"
proof
  assume "\<exists>e \<in> set (take n xs). P e"
  then obtain i where "i < length (take n xs)" and "P (take n xs ! i)"
    by (auto simp: in_set_conv_nth)
  then show "\<exists>i < n. P (xs ! i)" by auto
next
  assume "\<exists>i < n. P (xs ! i)"
  then obtain i where i: "i < n" "P (xs ! i)" by blast
  then have "take n xs ! i \<in> set (take n xs)" using n by (intro nth_mem) simp
  with i show "\<exists>e \<in> set (take n xs). P e" by auto
qed

lemma wentries_take:
  assumes j: "j < length \<pi>"
  shows "map (\<lambda>i. h (\<pi> ! i)) (wentries R E \<pi> j)
    = map h (filter (\<lambda>e. E (evt e) \<and> R (tstamp e) (time \<pi> j)) (take (Suc j) \<pi>))"
proof -
  let ?P = "\<lambda>e. E (evt e) \<and> R (tstamp e) (time \<pi> j)"
  have t: "map (\<lambda>i. \<pi> ! i) [0..<Suc j] = take (Suc j) \<pi>"
    using j by (intro nth_equalityI) (simp_all del: upt_Suc)
  have "wentries R E \<pi> j = filter (?P \<circ> (\<lambda>i. \<pi> ! i)) [0..<Suc j]"
    by (simp add: wentries_def comp_def time_def[symmetric])
  then have "map (\<lambda>i. h (\<pi> ! i)) (wentries R E \<pi> j)
      = map h (map (\<lambda>i. \<pi> ! i) (filter (?P \<circ> (\<lambda>i. \<pi> ! i)) [0..<Suc j]))"
    by simp
  also have "\<dots> = map h (filter ?P (take (Suc j) \<pi>))"
    by (simp only: filter_map[symmetric] t)
  finally show ?thesis .
qed

text \<open>The blocked trace. \<open>xarr\<close> keeps, for every name that has arrived, the greatest time
  of its arrivals up to the current entry: a factor \<open>f\<close> with maximum age \<open>m\<close> is fresh at an
  entry exactly if that time for \<open>[f]\<close> is at most \<open>m\<close> before the time of the entry
  (\<open>fresh_xarr\<close>), and \<open>xwithin\<close> is that comparison.\<close>

definition xwithin :: "int \<Rightarrow> int \<Rightarrow> int option \<Rightarrow> bool" where
  "xwithin k \<tau> c = (case c of None \<Rightarrow> False | Some t \<Rightarrow> \<tau> - t \<le> k)"

lemma xwithin_simps [simp]: "xwithin k \<tau> None = False" "xwithin k \<tau> (Some t) = (\<tau> - t \<le> k)"
  by (simp_all add: xwithin_def)

definition xarr :: "('n \<times> int) list \<Rightarrow> ('n, 'v, int, 's, 'a) entry \<Rightarrow> ('n \<times> int) list" where
  "xarr A e = (case evt e of
       Arrival x \<Rightarrow> (x, case map_of A x of None \<Rightarrow> tstamp e | Some t \<Rightarrow> max t (tstamp e))
                     # filter (\<lambda>(z, _). z \<noteq> x) A
     | _ \<Rightarrow> A)"

lemma map_of_filter_other: "x \<noteq> y \<Longrightarrow> map_of (filter (\<lambda>(z, _). z \<noteq> y) A) x = map_of A x"
  by (induction A) auto

lemma xwithin_max: "\<tau> - (case c of None \<Rightarrow> t | Some u \<Rightarrow> max u t) \<le> k \<longleftrightarrow> xwithin k \<tau> c \<or> \<tau> - t \<le> k"
  by (cases c) (auto simp: max_def)

lemma xwithin_xarr:
  "xwithin k \<tau> (map_of (xarr A e) x) \<longleftrightarrow> xwithin k \<tau> (map_of A x) \<or> (evt e = Arrival x \<and> \<tau> - tstamp e \<le> k)"
proof (cases "evt e")
  case (Arrival y)
  show ?thesis
  proof (cases "x = y")
    case True
    with Arrival show ?thesis by (simp add: xarr_def xwithin_max)
  next
    case False
    with Arrival show ?thesis by (simp add: xarr_def map_of_filter_other)
  qed
qed (simp_all add: xarr_def)

lemma fold_xarr:
  "xwithin k \<tau> (map_of (fold (\<lambda>e A. xarr A e) es A) x)
    \<longleftrightarrow> xwithin k \<tau> (map_of A x) \<or> (\<exists>e \<in> set es. evt e = Arrival x \<and> \<tau> - tstamp e \<le> k)"
  by (induction es arbitrary: A) (auto simp: xwithin_xarr)

lemma fresh_xarr:
  assumes j: "j < length \<pi>"
  shows "fresh m x \<pi> j \<longleftrightarrow> xwithin m (time \<pi> j) (map_of (fold (\<lambda>e A. xarr A e) (take (Suc j) \<pi>) []) x)"
proof -
  have "fresh m x \<pi> j \<longleftrightarrow> (\<exists>i < Suc j. evt (\<pi> ! i) = Arrival x \<and> time \<pi> j - tstamp (\<pi> ! i) \<le> m)"
    by (simp add: fresh_def time_def less_Suc_eq_le)
  also have "\<dots> \<longleftrightarrow> (\<exists>e \<in> set (take (Suc j) \<pi>). evt e = Arrival x \<and> time \<pi> j - tstamp e \<le> m)"
    using j by (simp add: ex_set_take)
  finally show ?thesis by (simp add: fold_xarr)
qed

text \<open>The blocked trace, read once from left to right: the state of an entry is its recorded state, read
  directly, and a stale factor is found by the latest arrivals up to the entry.\<close>

lemma btrace_xscan [code]:
  "btrace M \<pi> = map (\<lambda>(A, \<sigma>, \<tau>, e).
       (\<lambda>p. case p of
              [] \<Rightarrow> \<sigma> p
            | f # q \<Rightarrow> (case M f of None \<Rightarrow> \<sigma> p | Some m \<Rightarrow> if xwithin m \<tau> (map_of A [f]) then \<sigma> p else None),
        \<tau>, e))
     (zip (xscan xarr (\<lambda>A e. A) [] \<pi>) \<pi>)"
proof (rule nth_equalityI)
  fix j assume "j < length (btrace M \<pi>)"
  then have j: "j < length \<pi>" by simp
  obtain \<sigma> \<tau> e where e: "\<pi> ! j = (\<sigma>, \<tau>, e)" by (cases "\<pi> ! j") auto
  let ?A = "fold (\<lambda>e A. xarr A e) (take (Suc j) \<pi>) []"
  have fr: "fresh m [f] \<pi> j \<longleftrightarrow> xwithin m \<tau> (map_of ?A [f])" for m f
    using fresh_xarr[OF j] e by (simp add: time_def)
  have "blockp M \<pi> j = (\<lambda>p. case p of
              [] \<Rightarrow> \<sigma> p
            | f # q \<Rightarrow> (case M f of None \<Rightarrow> \<sigma> p | Some m \<Rightarrow> if xwithin m \<tau> (map_of ?A [f]) then \<sigma> p else None))"
    by (rule ext) (simp add: blockp_def st_def e fr split: list.split option.split)
  then show "btrace M \<pi> ! j = map (\<lambda>(A, \<sigma>, \<tau>, e).
       (\<lambda>p. case p of
              [] \<Rightarrow> \<sigma> p
            | f # q \<Rightarrow> (case M f of None \<Rightarrow> \<sigma> p | Some m \<Rightarrow> if xwithin m \<tau> (map_of A [f]) then \<sigma> p else None),
        \<tau>, e))
     (zip (xscan xarr (\<lambda>A e. A) [] \<pi>) \<pi>) ! j"
    using j e by (simp add: btrace_def xscan_nth time_def)
qed simp

text \<open>The derived values. A sum and a count carry the contributing entries up to the current
  one, the latest first (\<open>xpush\<close>): the time and the summand of each for a sum, the time for a
  count; at the entry, those in the window of its time are summed by \<open>ssum\<close>, which has no value when a
  summand has none (\<open>xsum\<close>), or counted. The strict sum of a list is that of the reversed
  list (\<open>ssum_rev\<close>).\<close>

definition xpush :: "('e \<Rightarrow> bool) \<Rightarrow> ('e \<Rightarrow> 'b) \<Rightarrow> 'b list \<Rightarrow> 'e \<Rightarrow> 'b list" where
  "xpush P h c e = (if P e then h e # c else c)"

lemma fold_xpush: "fold (\<lambda>e c. xpush P h c e) es c = rev (map h (filter P es)) @ c"
  by (induction es arbitrary: c) (simp_all add: xpush_def)

definition xsum :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> int \<Rightarrow> (int \<times> rat option) list \<Rightarrow> rat option" where
  "xsum R \<tau> c = ssum (map snd (filter (\<lambda>(t, _). R t \<tau>) c))"

lemma ssum_rev: "ssum (rev xs) = ssum xs"
proof (cases "None \<in> set xs")
  case True
  then have "ssum xs = None" "ssum (rev xs) = None" by (simp_all add: ssum_None_iff)
  then show ?thesis by simp
next
  case False
  then show ?thesis by (simp add: ssum_Some rev_map[symmetric])
qed

lemma xsum_wsum:
  assumes j: "j < length \<pi>"
  shows "xsum R (time \<pi> j)
      (rev (map (\<lambda>e. (tstamp e, Option.bind (sta e x) num)) (filter (\<lambda>e. E (evt e)) (take (Suc j) \<pi>))))
    = wsum num raw x R E \<pi> j"
proof -
  let ?h = "\<lambda>e. Option.bind (sta e x) num"
  have "map snd (filter (\<lambda>(t, _). R t (time \<pi> j))
          (rev (map (\<lambda>e. (tstamp e, ?h e)) (filter (\<lambda>e. E (evt e)) (take (Suc j) \<pi>)))))
      = rev (map ?h (filter (\<lambda>e. E (evt e) \<and> R (tstamp e) (time \<pi> j)) (take (Suc j) \<pi>)))"
    by (simp add: rev_filter[symmetric] filter_map filter_filter comp_def rev_map conj_commute)
  moreover have "map (\<lambda>i. ?h (\<pi> ! i)) (wentries R E \<pi> j)
      = map ?h (filter (\<lambda>e. E (evt e) \<and> R (tstamp e) (time \<pi> j)) (take (Suc j) \<pi>))"
    by (rule wentries_take[OF j])
  ultimately show ?thesis
    by (simp add: xsum_def wsum_def raw_def st_def ssum_rev)
qed

lemma xcnt_wcnt:
  assumes j: "j < length \<pi>"
  shows "length (filter (\<lambda>t. R t (time \<pi> j)) (rev (map tstamp (filter (\<lambda>e. E (evt e)) (take (Suc j) \<pi>)))))
    = wcnt R E \<pi> j"
proof -
  have "length (wentries R E \<pi> j) = length (filter (\<lambda>e. E (evt e) \<and> R (tstamp e) (time \<pi> j)) (take (Suc j) \<pi>))"
    using arg_cong[where f = length, OF wentries_take[OF j, of "\<lambda>e. e"]] by simp
  then show ?thesis
    by (simp add: wcnt_def rev_filter[symmetric] filter_map filter_filter comp_def conj_commute)
qed

text \<open>An event at most \<open>k\<close> ago: \<open>xmax\<close> keeps the greatest time of the event up to the
  current entry.\<close>

definition xmax :: "('n, 's, 'a) evp \<Rightarrow> int option \<Rightarrow> ('n, 'v, int, 's, 'a) entry \<Rightarrow> int option" where
  "xmax E c e = (if E (evt e) then Some (case c of None \<Rightarrow> tstamp e | Some t \<Rightarrow> max t (tstamp e)) else c)"

lemma fold_xmax:
  "xwithin k \<tau> (fold (\<lambda>e c. xmax E c e) es c)
    \<longleftrightarrow> xwithin k \<tau> c \<or> (\<exists>e \<in> set es. E (evt e) \<and> \<tau> - tstamp e \<le> k)"
  by (induction es arbitrary: c) (auto simp: xmax_def xwithin_max)

lemma xmax_occurred_within:
  assumes j: "j < length \<pi>"
  shows "xwithin k (time \<pi> j) (fold (\<lambda>e c. xmax E c e) (take (Suc j) \<pi>) None) = occurred_within E k \<pi> j"
proof -
  have "occurred_within E k \<pi> j \<longleftrightarrow> (\<exists>i < Suc j. E (evt (\<pi> ! i)) \<and> time \<pi> j - tstamp (\<pi> ! i) \<le> k)"
    by (simp add: occurred_within_def time_def less_Suc_eq_le)
  also have "\<dots> \<longleftrightarrow> (\<exists>e \<in> set (take (Suc j) \<pi>). E (evt e) \<and> time \<pi> j - tstamp e \<le> k)"
    using j by (simp add: ex_set_take)
  finally show ?thesis by (simp add: fold_xmax)
qed

text \<open>The phases: \<open>xfirst\<close> keeps the time of the first event, \<open>xseg\<close> the time of the first
  event after the last reset, and \<open>xphase\<close> gives the phase from it. The window from the first
  event is the window after the last reset with no reset (\<open>since_no_reset\<close>).\<close>

definition xfirst :: "('n, 's, 'a) evp \<Rightarrow> int option \<Rightarrow> ('n, 'v, int, 's, 'a) entry \<Rightarrow> int option" where
  "xfirst E c e = (case c of None \<Rightarrow> if E (evt e) then Some (tstamp e) else None | Some t \<Rightarrow> Some t)"

definition xseg :: "('n, 's, 'a) evp \<Rightarrow> ('n, 's, 'a) evp \<Rightarrow> int option \<Rightarrow> ('n, 'v, int, 's, 'a) entry \<Rightarrow> int option" where
  "xseg E R c e = (if R (evt e) then None else xfirst E c e)"

definition xphase :: "int \<Rightarrow> int \<Rightarrow> int option \<Rightarrow> phase" where
  "xphase k \<tau> c = (case c of None \<Rightarrow> NotYet | Some t \<Rightarrow> if \<tau> - t \<le> k then Running else Over)"

lemma find_snoc: "find P (xs @ [y]) = (case find P xs of None \<Rightarrow> if P y then Some y else None | Some x \<Rightarrow> Some x)"
  by (induction xs) simp_all

lemma fold_xseg:
  "j < length \<pi> \<Longrightarrow> fold (\<lambda>e c. xseg E R c e) (take (Suc j) \<pi>) None
    = map_option (time \<pi>) (find (\<lambda>i. seg_start R \<pi> j \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc j])"
proof (induction j)
  case 0
  then have t: "take (Suc 0) \<pi> = [\<pi> ! 0]" by (simp add: take_Suc_conv_app_nth)
  show ?case by (simp add: t xseg_def xfirst_def time_def)
next
  case (Suc j)
  have j: "j < length \<pi>" using Suc.prems by simp
  have t: "take (Suc (Suc j)) \<pi> = take (Suc j) \<pi> @ [\<pi> ! Suc j]"
    using Suc.prems by (simp add: take_Suc_conv_app_nth)
  have s: "seg_start R \<pi> j \<le> Suc j" by (rule seg_start_le)
  show ?case
  proof (cases "R (evt (\<pi> ! Suc j))")
    case True
    have "find (\<lambda>i. Suc (Suc j) \<le> i \<and> E (evt (\<pi> ! i))) [0..<Suc (Suc j)] = None"
      by (simp add: find_None_iff del: upt_Suc)
    with True show ?thesis by (simp add: t xseg_def del: upt_Suc)
  next
    case False
    have u: "[0..<Suc (Suc j)] = [0..<Suc j] @ [Suc j]" by simp
    from False have "seg_start R \<pi> (Suc j) = seg_start R \<pi> j" by simp
    with False Suc.IH[OF j] s show ?thesis
      by (simp add: t u xseg_def xfirst_def find_snoc time_def split: option.split del: upt_Suc)
  qed
qed

lemma xseg_phase_since:
  "j < length \<pi> \<Longrightarrow> xphase k (time \<pi> j) (fold (\<lambda>e c. xseg E R c e) (take (Suc j) \<pi>) None) = phase_since E R k \<pi> j"
  by (simp add: fold_xseg phase_since_def xphase_def split: option.split del: upt_Suc)

lemma xseg_never: "xseg E (\<lambda>e. False) = xfirst E"
  by (intro ext) (simp add: xseg_def)

lemma xfirst_phase_at:
  assumes j: "j < length \<pi>"
  shows "xphase k (time \<pi> j) (fold (\<lambda>e c. xfirst E c e) (take (Suc j) \<pi>) None) = phase_at E k \<pi> j"
proof -
  have "phase_at E k \<pi> j = phase_since E (\<lambda>e. False) k \<pi> j"
    using since_no_reset[OF j, of "\<lambda>e. False" E k] by simp
  with xseg_phase_since[OF j, of k E "\<lambda>e. False"] show ?thesis by (simp add: xseg_never)
qed

text \<open>The column of a derived factor: its values at all the entries of a trace, read once from left to right,
  read in the recorded states of the trace (the reading \<open>raw\<close> of \<open>run_d\<close>).\<close>

fun dcol :: "(path, name, act) dfactor \<Rightarrow> ctrace \<Rightarrow> atom option list" where
  "dcol (DSum x R E) \<pi> =
     xscan (xpush (\<lambda>e. E (evt e)) (\<lambda>e. (tstamp e, Option.bind (sta e x) num_of)))
       (\<lambda>c e. map_option ANum (xsum R (tstamp e) c)) [] \<pi>"
| "dcol (DTot x R E) \<pi> =
     xscan (xpush (\<lambda>e. E (evt e)) (\<lambda>e. (tstamp e, Option.bind (sta e x) num_of)))
       (\<lambda>c e. map_option ANum (if E (evt e) then xsum R (tstamp e) c
                               else lift2 (+) (xsum R (tstamp e) c) (Option.bind (sta e x) num_of))) [] \<pi>"
| "dcol (DCnt R E) \<pi> =
     xscan (xpush (\<lambda>e. E (evt e)) tstamp)
       (\<lambda>c e. Some (ANum (of_nat (length (filter (\<lambda>t. R t (tstamp e)) c))))) [] \<pi>"
| "dcol (DRecent E k) \<pi> = xscan (xmax E) (\<lambda>c e. Some (ABool (xwithin k (tstamp e) c))) None \<pi>"
| "dcol (DRunning E k) \<pi> = xscan (xfirst E) (\<lambda>c e. Some (ABool (xphase k (tstamp e) c = Running))) None \<pi>"
| "dcol (DOver E k) \<pi> = xscan (xfirst E) (\<lambda>c e. Some (ABool (xphase k (tstamp e) c = Over))) None \<pi>"
| "dcol (DSince E R k) \<pi> = xscan (xseg E R) (\<lambda>c e. Some (ABool (xphase k (tstamp e) c = Running))) None \<pi>"
| "dcol (DPast x k) \<pi> = map (\<lambda>e. map_option (\<lambda>t. ABool (t + k < tstamp e)) (Option.bind (sta e x) time_of)) \<pi>"

lemma dcol_length [simp]: "length (dcol d \<pi>) = length \<pi>"
  by (cases d) simp_all

lemma dcol_nth:
  assumes j: "j < length \<pi>"
  shows "dcol d \<pi> ! j = dval num_of time_of ANum ABool raw d \<pi> j"
proof -
  have tj: "tstamp (\<pi> ! j) = time \<pi> j" by (simp add: time_def)
  have rj: "sta (\<pi> ! j) = raw \<pi> j" by (simp add: raw_def st_def)
  show ?thesis
  proof (cases d)
    case (DSum x R E)
    with j show ?thesis by (simp add: xscan_nth fold_xpush tj xsum_wsum)
  next
    case (DTot x R E)
    with j show ?thesis by (simp add: xscan_nth fold_xpush tj rj xsum_wsum[symmetric] wtot_def)
  next
    case (DCnt R E)
    with j show ?thesis by (simp add: xscan_nth fold_xpush tj xcnt_wcnt)
  next
    case (DRecent E k)
    with j show ?thesis by (simp add: xscan_nth tj xmax_occurred_within)
  next
    case (DRunning E k)
    with j show ?thesis by (simp add: xscan_nth tj xfirst_phase_at)
  next
    case (DOver E k)
    with j show ?thesis by (simp add: xscan_nth tj xfirst_phase_at)
  next
    case (DSince E R k)
    with j show ?thesis by (simp add: xscan_nth tj xseg_phase_since)
  next
    case (DPast x k)
    with j show ?thesis by (simp add: tj rj)
  qed
qed

text \<open>The values of the table at every entry: \<open>xrows ds \<pi> ! j\<close> pairs every
  name of the table with its value at entry \<open>j\<close>, and \<open>xtrace\<close> gives a derived name that value
  and every other name its value in the recorded state. On every trace, \<open>xtrace ds\<close> is the
  derived trace of \<open>run_d\<close> at the table \<open>dtab ds\<close> (\<open>dtrace_xtrace\<close>).\<close>

definition xrows :: "(name \<times> dspec) list \<Rightarrow> ctrace \<Rightarrow> (name \<times> atom option) list list" where
  "xrows ds \<pi> =
     foldr (\<lambda>(y, s) rs. map (\<lambda>(v, r). (y, v) # r) (zip (dcol (dfac s) \<pi>) rs)) ds (map (\<lambda>e. []) \<pi>)"

lemma xrows_length [simp]: "length (xrows ds \<pi>) = length \<pi>"
  by (induction ds) (auto simp: xrows_def)

lemma xrows_Cons:
  "xrows ((y, s) # ds) \<pi> = map (\<lambda>(v, r). (y, v) # r) (zip (dcol (dfac s) \<pi>) (xrows ds \<pi>))"
  by (simp add: xrows_def)

lemma xrows_nth:
  "j < length \<pi> \<Longrightarrow> xrows ds \<pi> ! j = map (\<lambda>(y, s). (y, dcol (dfac s) \<pi> ! j)) ds"
proof (induction ds)
  case Nil
  then show ?case by (simp add: xrows_def)
next
  case (Cons d ds)
  then show ?case by (cases d) (simp add: xrows_Cons)
qed

definition xtrace :: "(name \<times> dspec) list \<Rightarrow> ctrace \<Rightarrow> ctrace" where
  "xtrace ds \<pi> = map (\<lambda>(r, \<sigma>, \<tau>, e).
       (\<lambda>p. case p of [y] \<Rightarrow> (case map_of r y of None \<Rightarrow> \<sigma> p | Some v \<Rightarrow> v) | _ \<Rightarrow> \<sigma> p, \<tau>, e))
     (zip (xrows ds \<pi>) \<pi>)"

lemma dtrace_xtrace: "dtrace (dread num_of time_of ANum ABool (dtab ds) raw) \<pi> = xtrace ds \<pi>"
proof (rule nth_equalityI)
  show "length (dtrace (dread num_of time_of ANum ABool (dtab ds) raw) \<pi>) = length (xtrace ds \<pi>)"
    by (simp add: xtrace_def)
next
  fix j assume "j < length (dtrace (dread num_of time_of ANum ABool (dtab ds) raw) \<pi>)"
  then have j: "j < length \<pi>" by simp
  obtain \<sigma> \<tau> e where e: "\<pi> ! j = (\<sigma>, \<tau>, e)" by (cases "\<pi> ! j") auto
  have m: "map_of (xrows ds \<pi> ! j) y
      = map_option (\<lambda>s. dval num_of time_of ANum ABool raw (dfac s) \<pi> j) (map_of ds y)" for y
    using j by (simp add: xrows_nth map_of_map dcol_nth)
  have "dread num_of time_of ANum ABool (dtab ds) raw \<pi> j
      = (\<lambda>p. case p of [y] \<Rightarrow> (case map_of (xrows ds \<pi> ! j) y of None \<Rightarrow> \<sigma> p | Some v \<Rightarrow> v) | _ \<Rightarrow> \<sigma> p)"
  proof (rule ext)
    fix p
    show "dread num_of time_of ANum ABool (dtab ds) raw \<pi> j p
        = (case p of [y] \<Rightarrow> (case map_of (xrows ds \<pi> ! j) y of None \<Rightarrow> \<sigma> p | Some v \<Rightarrow> v) | _ \<Rightarrow> \<sigma> p)"
    proof (cases p)
      case Nil
      then show ?thesis by (simp add: dread_def raw_def st_def e)
    next
      case (Cons y q)
      then show ?thesis by (cases q) (simp_all add: dread_def raw_def st_def e m split: option.split)
    qed
  qed
  then show "dtrace (dread num_of time_of ANum ABool (dtab ds) raw) \<pi> ! j = xtrace ds \<pi> ! j"
    using j e by (simp add: dtrace_nth xtrace_def time_def)
qed

text \<open>The evaluator with derived factors: \<open>run_xe\<close> with \<open>xtrace\<close> in the place of the derived
  trace, on the blocked trace, whose code is \<open>btrace_xscan\<close>. In \<open>xrows\<close> each value of the table appears once for
  each entry; that the exported code computes it once, however often the conditions read it, is
  a property of the generated code, not a theorem.\<close>

lemma run_xe_xtrace [code]:
  "run_xe ds sp obs = run_r (\<lambda>fs \<pi>. xtrace ds (btrace (max_age fs) \<pi>)) sp (erase_obs (map fst ds) obs)"
  by (simp add: run_xe_def run_e_def run_d_def dtrace_xtrace)


section \<open>Code equations for long traces in time order\<close>

text \<open>The two code equations of the section before leave places where the code of the
  exported evaluator reads the entries of a trace by their index, from the head of the list.
  Every evaluation runs through the first two of them and every prohibition through the other two: the test of the order of
  the times (\<open>time_order\<close>), the test of the types of the data (\<open>ill_typed\<close>), the decisions of
  the monitor (\<open>monitor_decisions\<close>) and the verdict and the report of a prohibition
  (\<open>pr_verdict\<close> and \<open>pr_report\<close> in \<open>term_line\<close>). And the column of a sum, a total or a count
  (\<open>dcol\<close>) carries every contributing entry up to the current one and sums or counts again,
  at every entry, those of them that lie in the window. This section proves five more code
  equations, each equal to the definition for every argument, and the exported code of these
  functions is that of the equations: \<open>time_order_xtorder\<close>, \<open>ill_typed_xtyped\<close>, \<open>monitor_decisions_xmon\<close>,
  \<open>term_line_xbreach\<close> and \<open>xrows_xcol\<close>. In the export the first four take the place of the
  definitions of \<open>time_order\<close>, \<open>ill_typed\<close> and \<open>term_line\<close> (\<open>TRIEL_Exec\<close>) and of
  \<open>monitor_decisions\<close> (\<open>TRIEL_Breach\<close>); with \<open>term_line_xbreach\<close> the exported code no longer
  holds \<open>pr_verdict\<close> with its code equation \<open>pr_verdict_code\<close>, \<open>pr_report\<close>, \<open>pr_pen_state\<close> and
  \<open>first_forbidden\<close>. No equation of the section before is replaced; \<open>xrows_xcol\<close> takes the place
  of the definition of \<open>xrows\<close>, which had none: a column is that of \<open>xcol\<close>, which for a sum, a total and a count
  on a trace in time order does not run the equations of \<open>dcol\<close> with \<open>xpush\<close> and \<open>xsum\<close>; these
  stay in the export for the traces that are not in time order. \<open>btrace_xscan\<close> and
  \<open>run_xe_xtrace\<close> stay the equations of \<open>btrace\<close> and of \<open>run_xe\<close>, and the obligations, the
  permissions, the composite terms and the invariants keep the equations they have. Each new
  equation reads its list once from left to right and carries what the next entry needs.
  Nothing is proved here about the time that the exported code takes.\<close>

text \<open>The order of the times. \<open>xordered\<close> compares every time with the one after it and is
  \<open>sorted\<close> (\<open>xordered_sorted\<close>); it is the test of the columns below. \<open>xtorder j t ts\<close> carries
  the time \<open>t\<close> before the first time of \<open>ts\<close> and the index \<open>j\<close> of that first time, and gives
  the index of the first time that is before the time before it: what \<open>time_order\<close> finds by
  reading both entries at every index (\<open>xtorder_find\<close>).\<close>

fun xordered :: "int list \<Rightarrow> bool" where
  "xordered [] = True"
| "xordered [t] = True"
| "xordered (t # u # ts) = (t \<le> u \<and> xordered (u # ts))"

lemma xordered_sorted: "xordered ts = sorted ts"
  by (induction ts rule: xordered.induct) (simp_all only: xordered.simps sorted0 sorted1 sorted2)

lemma xupt_Suc: "[0..<Suc n] = 0 # map Suc [0..<n]"
  by (simp add: upt_conv_Cons map_Suc_upt del: upt_Suc)

lemma xfind_append: "find P (xs @ ys) = (case find P xs of None \<Rightarrow> find P ys | Some x \<Rightarrow> Some x)"
  by (induction xs) simp_all

lemma xfind_map: "find P (map f xs) = map_option f (find (\<lambda>x. P (f x)) xs)"
  by (induction xs) simp_all

fun xtorder :: "nat \<Rightarrow> int \<Rightarrow> int list \<Rightarrow> nat option" where
  "xtorder j t [] = None"
| "xtorder j t (u # us) = (if u < t then Some j else xtorder (Suc j) u us)"

lemma xtorder_find:
  "xtorder k t ts = map_option (\<lambda>i. k + i) (find (\<lambda>i. ts ! i < (t # ts) ! i) [0..<length ts])"
proof (induction ts arbitrary: k t)
  case Nil
  show ?case by simp
next
  case (Cons u us)
  show ?case
    by (simp add: xupt_Suc xfind_map comp_def Cons.IH option.map_comp del: upt_Suc)
qed

lemma time_order_xtorder [code]:
  "time_order obs = (case map obs_time obs of [] \<Rightarrow> None | t # ts \<Rightarrow> xtorder 1 t ts)"
proof (cases obs)
  case Nil
  then show ?thesis by (simp add: time_order_def)
next
  case (Cons ob obs')
  have "find (\<lambda>i. obs_time (obs ! Suc i) < obs_time (obs ! i)) [0..<length obs']
      = find (\<lambda>i. map obs_time obs' ! i < (obs_time ob # map obs_time obs') ! i) [0..<length obs']"
  proof (rule find_cong[OF refl])
    fix i assume "i \<in> set [0..<length obs']"
    then have i: "i < length obs'" by simp
    then have "(obs_time ob # map obs_time obs') ! i = obs_time (obs ! i)"
      using Cons by (cases i) simp_all
    with i Cons show "(obs_time (obs ! Suc i) < obs_time (obs ! i))
        = (map obs_time obs' ! i < (obs_time ob # map obs_time obs') ! i)"
      by simp
  qed
  then show ?thesis
    using Cons
    by (simp add: time_order_def xtorder_find xupt_Suc xfind_map comp_def option.map_comp
        del: upt_Suc)
qed

text \<open>The types of the data. \<open>xtyped fs j obs\<close> reads the observations once, \<open>j\<close> being the index
  of the first of them, and at each one the factors in declaration order: the first ill-typed
  pair in the order of \<open>ill_typed\<close>, which reads the observation of every pair by its index.\<close>

fun xtyped :: "fdecl list \<Rightarrow> nat \<Rightarrow> observation list \<Rightarrow> (nat \<times> name) option" where
  "xtyped fs j [] = None"
| "xtyped fs j (ob # obs) =
     (case find (\<lambda>x. \<not> wt_fun interp (TOptional (fd_ty x)) (denaming (fd_name x) (fst ob))) fs of
        None \<Rightarrow> xtyped fs (Suc j) obs
      | Some x \<Rightarrow> Some (j, fd_name x))"

lemma xtyped_find:
  "xtyped fs k obs =
     map_option (\<lambda>(i, x). (k + i, fd_name x))
       (find (\<lambda>(i, x). \<not> wt_fun interp (TOptional (fd_ty x)) (denaming (fd_name x) (fst (obs ! i))))
          (concat (map (\<lambda>i. map (\<lambda>x. (i, x)) fs) [0..<length obs])))"
proof (induction obs arbitrary: k)
  case Nil
  show ?case by simp
next
  case (Cons ob obs)
  have c: "concat (map (\<lambda>i. map (\<lambda>x. (Suc i, x)) fs) js)
      = map (\<lambda>(i, x). (Suc i, x)) (concat (map (\<lambda>i. map (\<lambda>x. (i, x)) fs) js))" for js :: "nat list"
    by (simp add: map_concat comp_def)
  show ?case
    by (simp add: xupt_Suc xfind_append xfind_map comp_def c Cons.IH case_prod_unfold
        option.map_comp split: option.split del: upt_Suc)
qed

lemma ill_typed_xtyped [code]: "ill_typed fs obs = xtyped fs 0 obs"
  by (simp add: ill_typed_def xtyped_find)

text \<open>The decisions of the monitor. \<open>xmon s a c j \<sigma> es\<close> carries the index \<open>j\<close> of the first
  entry of \<open>es\<close> and the state \<open>\<sigma>\<close> of the entry before it, in which the monitor decides an
  action of that entry; \<open>monitor_decisions\<close> reads the action and that state by the index.\<close>

fun xmon :: "'s \<Rightarrow> 'a \<Rightarrow> ('n, 'v :: value_order) expr \<Rightarrow> nat \<Rightarrow> ('n, 'v) state
    \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> (nat \<times> bool) list" where
  "xmon s a c j \<sigma> [] = []"
| "xmon s a c j \<sigma> (e # es) =
     (if does s a (evt e) then (j, blocks c \<sigma>) # xmon s a c (Suc j) (sta e) es
      else xmon s a c (Suc j) (sta e) es)"

lemma xmon_map:
  "xmon s a c k (sta e0) es =
     map (\<lambda>i. (k + i, blocks c (sta ((e0 # es) ! i))))
       (filter (\<lambda>i. does s a (evt (es ! i))) [0..<length es])"
proof (induction es arbitrary: k e0)
  case Nil
  show ?case by simp
next
  case (Cons e es)
  show ?case
    by (simp add: xupt_Suc filter_map comp_def Cons.IH del: upt_Suc)
qed

lemma monitor_decisions_xmon [code]:
  "monitor_decisions s a c \<pi> = (case \<pi> of [] \<Rightarrow> [] | e # es \<Rightarrow> xmon s a c 1 (sta e) es)"
proof (cases \<pi>)
  case Nil
  then show ?thesis by (simp add: monitor_decisions_def)
next
  case (Cons e es)
  have u: "[1..<length \<pi>] = map Suc [0..<length es]"
    using Cons by (simp add: map_Suc_upt del: upt_Suc)
  show ?thesis
    unfolding monitor_decisions_def u using Cons
    by (simp add: xmon_map filter_map comp_def st_def del: upt_Suc)
qed

text \<open>A prohibition. \<open>xforb s a c \<sigma> es\<close> carries the state \<open>\<sigma>\<close> of the entry before the first
  entry of \<open>es\<close> and gives, at the first forbidden action, that state and the time of the
  action; \<open>xbreach\<close> starts it at the second entry of the trace. The time is that of the breach
  and the state is the one in which the penalties are computed (\<open>pr_pen_state\<close>): the verdict of
  a prohibition and its report are read from the result (\<open>pr_verdict_xbreach\<close>,
  \<open>pr_report_xbreach\<close>), where \<open>pr_verdict_code\<close> and \<open>first_forbidden\<close> each search all the
  indices with \<open>forbidden\<close>, which reads two entries by their index. \<open>term_line_xbreach\<close> is the
  definition of \<open>term_line\<close> with these in the line of a prohibition.\<close>

fun xforb :: "'s \<Rightarrow> 'a \<Rightarrow> ('n, 'v :: value_order) expr \<Rightarrow> ('n, 'v) state
    \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> (('n, 'v) state \<times> int) option" where
  "xforb s a c \<sigma> [] = None"
| "xforb s a c \<sigma> (e # es) =
     (if does s a (evt e) \<and> eval c \<sigma> = Some True then Some (\<sigma>, tstamp e)
      else xforb s a c (sta e) es)"

lemma xforb_find:
  "xforb s a c (sta e0) es =
     map_option (\<lambda>i. (sta ((e0 # es) ! i), tstamp (es ! i)))
       (find (\<lambda>i. does s a (evt (es ! i)) \<and> eval c (sta ((e0 # es) ! i)) = Some True)
          [0..<length es])"
proof (induction es arbitrary: e0)
  case Nil
  show ?case by simp
next
  case (Cons e es)
  show ?case
    by (simp add: xupt_Suc xfind_map comp_def Cons.IH option.map_comp del: upt_Suc)
qed

definition xbreach :: "'s \<Rightarrow> 'a \<Rightarrow> ('n, 'v :: value_order) expr \<Rightarrow> ('n, 'v, 's, 'a) itrace
    \<Rightarrow> (('n, 'v) state \<times> int) option" where
  "xbreach s a c \<pi> = (case \<pi> of [] \<Rightarrow> None | e # es \<Rightarrow> xforb s a c (sta e) es)"

lemma xbreach_find:
  "xbreach s a c \<pi>
    = map_option (\<lambda>j. (st \<pi> (j - 1), time \<pi> j)) (find (forbidden s a c \<pi>) [0..<length \<pi>])"
proof (cases \<pi>)
  case Nil
  then show ?thesis by (simp add: xbreach_def)
next
  case (Cons e es)
  have "find (\<lambda>i. forbidden s a c \<pi> (Suc i)) [0..<length es]
      = find (\<lambda>i. does s a (evt (es ! i)) \<and> eval c (sta ((e # es) ! i)) = Some True)
          [0..<length es]"
  proof (rule find_cong[OF refl])
    fix i assume "i \<in> set [0..<length es]"
    then have "i < length es" by simp
    then show "forbidden s a c \<pi> (Suc i)
        = (does s a (evt (es ! i)) \<and> eval c (sta ((e # es) ! i)) = Some True)"
      using Cons by (simp add: forbidden_def st_def)
  qed
  moreover have "\<not> forbidden s a c \<pi> 0" by (simp add: forbidden_def)
  ultimately show ?thesis
    using Cons
    by (simp add: xbreach_def xforb_find xupt_Suc xfind_map comp_def option.map_comp st_def time_def
        del: upt_Suc)
qed

lemma pr_verdict_xbreach:
  "pr_verdict s a c \<pi> = (case xbreach s a c \<pi> of None \<Rightarrow> Pending | Some (\<sigma>, \<tau>) \<Rightarrow> Breached \<tau>)"
  by (simp add: pr_verdict_code xbreach_find split: option.split)

lemma pr_report_xbreach:
  "pr_report num s a c acts \<pi>
    = (case xbreach s a c \<pi> of None \<Rightarrow> [] | Some (\<sigma>, \<tau>) \<Rightarrow> report_actions num \<sigma> acts)"
  by (simp add: pr_report_def pr_verdict_code pr_pen_state_def first_forbidden_def xbreach_find
      split: option.split)

lemma term_line_xbreach:
  "term_line \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi> i =
     (case blk ! i of
        SMust s a D F \<Rightarrow> must_line \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi> i s a D F
      | SMustNot s a c \<Rightarrow>
          (case xbreach s a c \<pi> of
             None \<Rightarrow> LMustNot (Suc i) s a Pending []
           | Some (\<sigma>, \<tau>) \<Rightarrow>
               LMustNot (Suc i) s a (Breached \<tau>) (report_actions num_of \<sigma> (handler_of blk i)))
      | SMay s a c \<Rightarrow> LMay (Suc i) s a (may_verdict s a c \<pi>)
      | SMustElse s a d s' a' D' \<Rightarrow> else_line \<tau>\<^sub>0 \<sigma>\<^sub>0 \<pi> i s a d s' a' D'
      | SOnBreach s acts \<Rightarrow> LOnBreach (Suc i) s (map_option Suc (bound_to blk i s))
      | _ \<Rightarrow> composite_line (Suc i) (benv blk ! i) \<pi>)"
  by (simp add: term_line_def pr_verdict_xbreach pr_report_xbreach split: sterm.split option.split)

text \<open>Two scans give the same list when a relation between their carried values, which may
  depend on the entries still to come, holds at the start and every step keeps it and gives
  equal results (\<open>xscan_sim\<close>).\<close>

lemma xscan_sim:
  assumes "I c d es"
    and "\<And>c d e es. I c d (e # es) \<Longrightarrow> I (f c e) (f' d e) es \<and> g (f c e) e = g' (f' d e) e"
  shows "xscan f g c es = xscan f' g' d es"
  using assms(1)
proof (induction es arbitrary: c d)
  case Nil
  show ?case by simp
next
  case (Cons e es)
  from assms(2)[OF Cons.prems] have "I (f c e) (f' d e) es" and "g (f c e) e = g' (f' d e) e"
    by simp_all
  with Cons.IH show ?case by (simp add: Let_def)
qed

text \<open>The windows. If a time \<open>t\<close> is in the window of a time \<open>\<tau>'\<close>, every time from \<open>t\<close> on is in
  the window of every time after it up to \<open>\<tau>'\<close> (\<open>xwindow\<close>). Both kinds of window have this
  property, for every length and every period, the negative ones and the period 0 among them
  (\<open>xwindow_wrel\<close>). So among entries in time order, none later than \<open>\<tau>\<close>, those in the window of
  \<open>\<tau>\<close> are what is left when the entries outside it are dropped from the front
  (\<open>xwindow_filter\<close>), and an entry that has left the window of a time is in the window of no
  later time.\<close>

definition xwindow :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> bool" where
  "xwindow R \<longleftrightarrow> (\<forall>t u \<tau> \<tau>'. R t \<tau>' \<longrightarrow> t \<le> u \<longrightarrow> u \<le> \<tau> \<longrightarrow> \<tau> \<le> \<tau>' \<longrightarrow> R u \<tau>)"

lemma xwindow_sliding: "xwindow (sliding W)"
  by (auto simp: xwindow_def sliding_def)

lemma xwindow_calendar: "xwindow (calendar P \<phi>)"
proof -
  have "(u - \<phi>) div P = (\<tau> - \<phi>) div P"
    if eq: "(t - \<phi>) div P = (\<tau>' - \<phi>) div P" and le: "t \<le> u" "u \<le> \<tau>" "\<tau> \<le> \<tau>'" for t u \<tau> \<tau>' :: int
  proof (cases "0 < P")
    case True
    with le have "(t - \<phi>) div P \<le> (u - \<phi>) div P" and "(u - \<phi>) div P \<le> (\<tau> - \<phi>) div P"
      and "(\<tau> - \<phi>) div P \<le> (\<tau>' - \<phi>) div P"
      by (simp_all add: zdiv_mono1)
    with eq show ?thesis by simp
  next
    case False
    show ?thesis
    proof (cases "P = 0")
      case True
      then show ?thesis by simp
    next
      case nz: False
      with False have "P < 0" by simp
      with le have "(u - \<phi>) div P \<le> (t - \<phi>) div P" and "(\<tau> - \<phi>) div P \<le> (u - \<phi>) div P"
        and "(\<tau>' - \<phi>) div P \<le> (\<tau> - \<phi>) div P"
        by (simp_all add: zdiv_mono1_neg)
      with eq show ?thesis by simp
    qed
  qed
  then show ?thesis unfolding xwindow_def calendar_def by blast
qed

lemma xwindow_wrel: "xwindow (wrel w)"
  by (cases w) (simp_all add: xwindow_sliding xwindow_calendar)

lemma xwindow_filter:
  assumes R: "xwindow R"
  shows "sorted (map fst q) \<Longrightarrow> \<forall>x \<in> set q. fst x \<le> \<tau>
    \<Longrightarrow> filter (\<lambda>(t, v). R t \<tau>) q = dropWhile (\<lambda>(t, v). \<not> R t \<tau>) q"
proof (induction q)
  case Nil
  show ?case by simp
next
  case (Cons x q)
  show ?case
  proof (cases "R (fst x) \<tau>")
    case True
    have "R (fst y) \<tau>" if y: "y \<in> set q" for y
    proof -
      from Cons.prems y have "fst x \<le> fst y" and "fst y \<le> \<tau>" by simp_all
      with R True show ?thesis unfolding xwindow_def by blast
    qed
    then have "filter (\<lambda>(t, v). R t \<tau>) q = q" by (simp add: filter_id_conv case_prod_unfold)
    with True show ?thesis by (simp add: case_prod_unfold)
  next
    case False
    with Cons show ?thesis by (simp add: case_prod_unfold)
  qed
qed

text \<open>The sum of a window. The entries of a window are kept with their times and their
  summands, the earliest first. \<open>xtot\<close> adds the summands that have a value and \<open>xnone\<close> counts
  those that have none: the strict sum \<open>ssum\<close> is \<open>xtot\<close> when \<open>xnone\<close> is 0 and has no value
  otherwise (\<open>ssum_xtot\<close>), so a summand without a value is counted, not dropped, and the sum has
  no value for as long as that summand is in the window. \<open>xdrop\<close> removes from the front the
  entries whose time is out, takes their summands from the sum and from the count, and stops at
  the first entry that is not out (\<open>xdrop_dropWhile\<close>).\<close>

fun xtot :: "(int \<times> rat option) list \<Rightarrow> rat" where
  "xtot [] = 0"
| "xtot ((t, None) # q) = xtot q"
| "xtot ((t, Some r) # q) = r + xtot q"

fun xnone :: "(int \<times> rat option) list \<Rightarrow> nat" where
  "xnone [] = 0"
| "xnone ((t, None) # q) = Suc (xnone q)"
| "xnone ((t, Some r) # q) = xnone q"

lemma xtot_append [simp]: "xtot (p @ q) = xtot p + xtot q"
  by (induction p rule: xtot.induct) simp_all

lemma xnone_append [simp]: "xnone (p @ q) = xnone p + xnone q"
  by (induction p rule: xnone.induct) simp_all

lemma ssum_xtot: "ssum (map snd q) = (if xnone q = 0 then Some (xtot q) else None)"
  by (induction q rule: xtot.induct) simp_all

fun xdrop :: "(int \<Rightarrow> bool) \<Rightarrow> (int \<times> rat option) list \<Rightarrow> rat \<Rightarrow> nat
    \<Rightarrow> (int \<times> rat option) list \<times> rat \<times> nat" where
  "xdrop out [] s m = ([], s, m)"
| "xdrop out ((t, v) # q) s m =
     (if out t then (case v of None \<Rightarrow> xdrop out q s (m - 1) | Some r \<Rightarrow> xdrop out q (s - r) m)
      else ((t, v) # q, s, m))"

lemma xdrop_dropWhile:
  "xdrop out q (xtot q + s) (xnone q + m)
    = (dropWhile (\<lambda>(t, v). out t) q,
       xtot (dropWhile (\<lambda>(t, v). out t) q) + s, xnone (dropWhile (\<lambda>(t, v). out t) q) + m)"
  by (induction q rule: xtot.induct) (simp_all add: add.assoc)

text \<open>The carried value of a window is \<open>(f, b, s, m)\<close>: the entries of the window are those of
  \<open>f\<close> followed by those of \<open>b\<close> in reverse (\<open>xwq\<close>), \<open>s\<close> is their \<open>xtot\<close> and \<open>m\<close> their \<open>xnone\<close>
  (\<open>xwok\<close>), and the sum of the window is read from \<open>s\<close> and \<open>m\<close> alone (\<open>xwout\<close>, \<open>xwout_ssum\<close>).
  \<open>xwadd\<close> puts a new entry at the head of \<open>b\<close>, which is the end of the window. \<open>xwcut\<close> drops
  from the front the entries that are out: from \<open>f\<close>, and when nothing of \<open>f\<close> is left, from the
  reverse of \<open>b\<close>, which then becomes \<open>f\<close> (\<open>xwcut_xwq\<close>). A step \<open>xwstep\<close> adds the entry if it
  contributes and then drops the entries that are outside the window of its time.\<close>

fun xwq :: "(int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat
    \<Rightarrow> (int \<times> rat option) list" where
  "xwq (f, b, s, m) = f @ rev b"

fun xwok :: "(int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat \<Rightarrow> bool" where
  "xwok (f, b, s, m) \<longleftrightarrow> s = xtot (f @ rev b) \<and> m = xnone (f @ rev b)"

fun xwout :: "(int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat
    \<Rightarrow> rat option" where
  "xwout (f, b, s, m) = (if m = 0 then Some s else None)"

fun xwadd :: "int \<Rightarrow> rat option
    \<Rightarrow> (int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat
    \<Rightarrow> (int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat" where
  "xwadd \<tau> None (f, b, s, m) = (f, (\<tau>, None) # b, s, Suc m)"
| "xwadd \<tau> (Some r) (f, b, s, m) = (f, (\<tau>, Some r) # b, s + r, m)"

fun xwcut :: "(int \<Rightarrow> bool)
    \<Rightarrow> (int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat
    \<Rightarrow> (int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat" where
  "xwcut out (f, b, s, m) =
     (case xdrop out f s m of
        ([], s', m') \<Rightarrow> (case xdrop out (rev b) s' m' of (f', s'', m'') \<Rightarrow> (f', [], s'', m''))
      | (x # f', s', m') \<Rightarrow> (x # f', b, s', m'))"

definition xwstep :: "(int \<Rightarrow> int \<Rightarrow> bool) \<Rightarrow> (('n, 'v, int, 's, 'a) entry \<Rightarrow> bool)
    \<Rightarrow> (('n, 'v, int, 's, 'a) entry \<Rightarrow> rat option)
    \<Rightarrow> (int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat
    \<Rightarrow> ('n, 'v, int, 's, 'a) entry
    \<Rightarrow> (int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat" where
  "xwstep R P h c e =
     xwcut (\<lambda>t. \<not> R t (tstamp e)) (if P e then xwadd (tstamp e) (h e) c else c)"

lemma xwout_ssum: "xwok c \<Longrightarrow> xwout c = ssum (map snd (xwq c))"
  by (cases c) (simp add: ssum_xtot del: map_append)

lemma xwadd_xwq: "xwq (xwadd \<tau> v c) = xwq c @ [(\<tau>, v)]"
  by (induction \<tau> v c rule: xwadd.induct) simp_all

lemma xwadd_xwok: "xwok c \<Longrightarrow> xwok (xwadd \<tau> v c)"
  by (induction \<tau> v c rule: xwadd.induct) simp_all

lemma xwcut_xwq:
  assumes "xwok c"
  shows "xwq (xwcut out c) = dropWhile (\<lambda>(t, v). out t) (xwq c)" and "xwok (xwcut out c)"
proof -
  obtain f b s m where c: "c = (f, b, s, m)" by (cases c) auto
  let ?O = "\<lambda>(t, v). out t"
  from assms c have s: "s = xtot f + xtot (rev b)" and m: "m = xnone f + xnone (rev b)"
    by simp_all
  have d: "xdrop out f s m
      = (dropWhile ?O f, xtot (dropWhile ?O f) + xtot (rev b),
         xnone (dropWhile ?O f) + xnone (rev b))"
    unfolding s m by (rule xdrop_dropWhile)
  have r: "xdrop out (rev b) (xtot (rev b)) (xnone (rev b))
      = (dropWhile ?O (rev b), xtot (dropWhile ?O (rev b)), xnone (dropWhile ?O (rev b)))"
    using xdrop_dropWhile[of out "rev b" 0 0] by simp
  have "xwq (xwcut out c) = dropWhile ?O (xwq c) \<and> xwok (xwcut out c)"
  proof (cases "dropWhile ?O f")
    case Nil
    then have "\<forall>x \<in> set f. ?O x" by simp
    then have a: "dropWhile ?O (f @ rev b) = dropWhile ?O (rev b)" by simp
    have "xwcut out c
        = (dropWhile ?O (rev b), [], xtot (dropWhile ?O (rev b)), xnone (dropWhile ?O (rev b)))"
      by (simp add: c d Nil r del: dropWhile_eq_Nil_conv)
    with a show ?thesis by (simp add: c)
  next
    case (Cons x f')
    then have "\<not> (\<forall>x \<in> set f. ?O x)" by (simp flip: dropWhile_eq_Nil_conv)
    then obtain y where "y \<in> set f" and "\<not> ?O y" by blast
    then have a: "dropWhile ?O (f @ rev b) = dropWhile ?O f @ rev b" by (rule dropWhile_append1)
    have "xwcut out c
        = (dropWhile ?O f, b, xtot (dropWhile ?O f) + xtot (rev b),
           xnone (dropWhile ?O f) + xnone (rev b))"
      by (simp add: c d Cons)
    with a show ?thesis by (simp add: c)
  qed
  then show "xwq (xwcut out c) = dropWhile ?O (xwq c)" and "xwok (xwcut out c)" by simp_all
qed

text \<open>The scan with a window and the scan of \<open>dcol\<close>. \<open>xwinv R c d es\<close> relates the carried
  value \<open>c\<close> of the first to the list \<open>d\<close> that \<open>xpush\<close> carries in the second, the latest entry
  first, before the entries \<open>es\<close> still to come: \<open>es\<close> and the reverse of \<open>d\<close> are in time order,
  no time of \<open>d\<close> is later than a time of \<open>es\<close>, and the reverse of \<open>d\<close> is the window of \<open>c\<close> after
  entries that are in the window of no time of \<open>es\<close>. For a relation with the property of a
  window a step keeps this and gives the sum that \<open>xsum\<close> gives (\<open>xwinv_step\<close>). So on a trace in
  time order the two scans give the same list, whatever is computed from the sum and the entry
  (\<open>xwscan_xsum\<close>).\<close>

definition xwinv :: "(int \<Rightarrow> int \<Rightarrow> bool)
    \<Rightarrow> (int \<times> rat option) list \<times> (int \<times> rat option) list \<times> rat \<times> nat
    \<Rightarrow> (int \<times> rat option) list \<Rightarrow> ('n, 'v, int, 's, 'a) entry list \<Rightarrow> bool" where
  "xwinv R c d es \<longleftrightarrow>
     xwok c \<and> sorted (map tstamp es) \<and> sorted (map fst (rev d))
     \<and> (\<forall>x \<in> set d. \<forall>e \<in> set es. fst x \<le> tstamp e)
     \<and> (\<exists>dead. rev d = dead @ xwq c \<and> (\<forall>x \<in> set dead. \<forall>e \<in> set es. \<not> R (fst x) (tstamp e)))"

lemma xwinv_step:
  assumes R: "xwindow R" and inv: "xwinv R c d (e # es)"
  shows "xwinv R (xwstep R P h c e) (xpush P (\<lambda>e. (tstamp e, h e)) d e) es
    \<and> xwout (xwstep R P h c e) = xsum R (tstamp e) (xpush P (\<lambda>e. (tstamp e, h e)) d e)"
proof -
  let ?\<tau> = "tstamp e"
  let ?c1 = "if P e then xwadd ?\<tau> (h e) c else c"
  let ?d1 = "xpush P (\<lambda>e. (tstamp e, h e)) d e"
  let ?O = "\<lambda>(t, v). \<not> R t ?\<tau>"
  let ?c2 = "xwstep R P h c e"
  from inv obtain dead where ok: "xwok c" and se: "sorted (map tstamp (e # es))"
    and sd: "sorted (map fst (rev d))"
    and le: "\<forall>x \<in> set d. \<forall>e' \<in> set (e # es). fst x \<le> tstamp e'"
    and dd: "rev d = dead @ xwq c"
    and out: "\<forall>x \<in> set dead. \<forall>e' \<in> set (e # es). \<not> R (fst x) (tstamp e')"
    unfolding xwinv_def by blast
  from se have \<tau>: "\<forall>e' \<in> set es. ?\<tau> \<le> tstamp e'" and ses: "sorted (map tstamp es)" by simp_all
  have ok1: "xwok ?c1" using ok by (simp add: xwadd_xwok)
  have q1: "rev ?d1 = dead @ xwq ?c1" using dd by (simp add: xpush_def xwadd_xwq)
  have s1: "sorted (map fst (rev ?d1))" using sd le by (simp add: xpush_def sorted_append)
  have le1: "\<forall>x \<in> set ?d1. fst x \<le> ?\<tau>" using le by (simp add: xpush_def)
  have c2: "xwq ?c2 = dropWhile ?O (xwq ?c1)" and ok2: "xwok ?c2"
    using xwcut_xwq[OF ok1, of "\<lambda>t. \<not> R t ?\<tau>"] by (simp_all add: xwstep_def)
  from s1 have sq: "sorted (map fst (xwq ?c1))" unfolding q1 by (simp add: sorted_append)
  have "set (xwq ?c1) \<subseteq> set (rev ?d1)" unfolding q1 by simp
  with le1 have lq: "\<forall>x \<in> set (xwq ?c1). fst x \<le> ?\<tau>" by auto
  have fl: "filter (\<lambda>(t, v). R t ?\<tau>) (xwq ?c1) = dropWhile ?O (xwq ?c1)"
    using R sq lq by (rule xwindow_filter)
  have "xsum R ?\<tau> ?d1 = ssum (rev (map snd (filter (\<lambda>(t, v). R t ?\<tau>) ?d1)))"
    by (simp add: xsum_def ssum_rev)
  also have "\<dots> = ssum (map snd (filter (\<lambda>(t, v). R t ?\<tau>) (rev ?d1)))"
    by (simp add: rev_map rev_filter)
  also have "\<dots> = ssum (map snd (filter (\<lambda>(t, v). R t ?\<tau>) (xwq ?c1)))"
    unfolding q1 using out by (simp add: case_prod_unfold)
  also have "\<dots> = xwout ?c2" by (simp add: fl c2 xwout_ssum[OF ok2])
  finally have o: "xwout ?c2 = xsum R ?\<tau> ?d1" by simp
  let ?dead = "dead @ takeWhile ?O (xwq ?c1)"
  have r2: "rev ?d1 = ?dead @ xwq ?c2" by (simp add: q1 c2)
  have o2: "\<forall>x \<in> set ?dead. \<forall>e' \<in> set es. \<not> R (fst x) (tstamp e')"
  proof (intro ballI)
    fix x e' assume x: "x \<in> set ?dead" and e': "e' \<in> set es"
    show "\<not> R (fst x) (tstamp e')"
    proof (cases "x \<in> set dead")
      case True
      with out e' show ?thesis by simp
    next
      case False
      with x have "x \<in> set (takeWhile ?O (xwq ?c1))" by simp
      then have m: "x \<in> set (xwq ?c1)" and n: "\<not> R (fst x) ?\<tau>"
        by (auto dest: set_takeWhileD)
      from m lq have "fst x \<le> ?\<tau>" by simp
      moreover from \<tau> e' have "?\<tau> \<le> tstamp e'" by simp
      ultimately show ?thesis using R n unfolding xwindow_def by blast
    qed
  qed
  have l2: "\<forall>x \<in> set ?d1. \<forall>e' \<in> set es. fst x \<le> tstamp e'"
    using le \<tau> by (simp add: xpush_def)
  from ok2 ses s1 l2 r2 o2 have "xwinv R ?c2 ?d1 es" unfolding xwinv_def by blast
  with o show ?thesis by simp
qed

lemma xwscan_xsum:
  assumes R: "xwindow R" and \<pi>: "sorted (map tstamp \<pi>)"
  shows "xscan (xwstep R P h) (\<lambda>c e. G (xwout c) e) ([], [], 0, 0) \<pi>
    = xscan (xpush P (\<lambda>e. (tstamp e, h e))) (\<lambda>c e. G (xsum R (tstamp e) c) e) [] \<pi>"
proof (rule xscan_sim[where I = "xwinv R"])
  show "xwinv R ([], [], 0, 0) [] \<pi>" using \<pi> by (simp add: xwinv_def)
  show "xwinv R (xwstep R P h c e) (xpush P (\<lambda>e. (tstamp e, h e)) d e) es
      \<and> G (xwout (xwstep R P h c e)) e
        = G (xsum R (tstamp e) (xpush P (\<lambda>e. (tstamp e, h e)) d e)) e"
    if "xwinv R c d (e # es)" for c d e es
    using xwinv_step[OF R that] by simp
qed

text \<open>A count is the sum of a one for every contributing entry: the scan of \<open>dcol\<close> for a count,
  which carries the times alone, gives what the scan for a sum gives with the summand 1
  (\<open>xcnt_xsum\<close>).\<close>

lemma xcnt_ssum:
  "\<forall>x \<in> set d. snd x = Some 1 \<Longrightarrow>
     ssum (map snd (filter (\<lambda>(t, v). R t \<tau>) d))
       = Some (of_nat (length (filter (\<lambda>t. R t \<tau>) (map fst d))))"
  by (induction d) (simp_all add: case_prod_unfold)

lemma xcnt_xsum:
  "xscan (xpush P tstamp) (\<lambda>c e. Some (ANum (of_nat (length (filter (\<lambda>t. R t (tstamp e)) c))))) [] \<pi>
    = xscan (xpush P (\<lambda>e. (tstamp e, Some 1))) (\<lambda>c e. map_option ANum (xsum R (tstamp e) c)) [] \<pi>"
  by (rule xscan_sim[where I = "\<lambda>c d es. c = map fst d \<and> (\<forall>x \<in> set d. snd x = Some 1)"])
    (simp_all add: xpush_def xsum_def xcnt_ssum)

text \<open>The column of a derived factor, from its entry in the table. For a sum, a total and a
  count on a trace whose times are in order (\<open>xordered\<close>), \<open>xcol\<close> is the scan with the window;
  on any other trace, and for the other kinds of factor, it is \<open>dcol\<close> of the section before. On
  every trace it is the column of \<open>dcol\<close> (\<open>xcol_dcol\<close>), and \<open>xrows_xcol\<close> is the definition of
  \<open>xrows\<close> with \<open>xcol\<close> in the place of \<open>dcol\<close>. A trace that \<open>evaluate\<close> reads has passed
  \<open>time_order\<close>, so its times are in order.\<close>

fun xcol :: "dspec \<Rightarrow> ctrace \<Rightarrow> atom option list" where
  "xcol (XSum x w E) \<pi> =
     (if xordered (map tstamp \<pi>)
      then xscan (xwstep (wrel w) (\<lambda>e. evp E (evt e)) (\<lambda>e. Option.bind (sta e x) num_of))
             (\<lambda>c e. map_option ANum (xwout c)) ([], [], 0, 0) \<pi>
      else dcol (dfac (XSum x w E)) \<pi>)"
| "xcol (XTot x w E) \<pi> =
     (if xordered (map tstamp \<pi>)
      then xscan (xwstep (wrel w) (\<lambda>e. evp E (evt e)) (\<lambda>e. Option.bind (sta e x) num_of))
             (\<lambda>c e. map_option ANum (if evp E (evt e) then xwout c
                                     else lift2 (+) (xwout c) (Option.bind (sta e x) num_of)))
             ([], [], 0, 0) \<pi>
      else dcol (dfac (XTot x w E)) \<pi>)"
| "xcol (XCnt w E) \<pi> =
     (if xordered (map tstamp \<pi>)
      then xscan (xwstep (wrel w) (\<lambda>e. evp E (evt e)) (\<lambda>e. Some 1))
             (\<lambda>c e. map_option ANum (xwout c)) ([], [], 0, 0) \<pi>
      else dcol (dfac (XCnt w E)) \<pi>)"
| "xcol s \<pi> = dcol (dfac s) \<pi>"

lemma xcol_dcol: "xcol s \<pi> = dcol (dfac s) \<pi>"
proof (cases "xordered (map tstamp \<pi>)")
  case False
  then show ?thesis by (cases s) simp_all
next
  case True
  then have \<pi>: "sorted (map tstamp \<pi>)" by (simp add: xordered_sorted)
  show ?thesis
  proof (cases s)
    case (XSum x w E)
    with True show ?thesis
      by (simp add: xwscan_xsum[OF xwindow_wrel \<pi>, where G = "\<lambda>r e. map_option ANum r"])
  next
    case (XTot x w E)
    with True show ?thesis
      by (simp add: xwscan_xsum[OF xwindow_wrel \<pi>, where G = "\<lambda>r e. map_option ANum
            (if evp E (evt e) then r else lift2 (+) r (Option.bind (sta e x) num_of))"])
  next
    case (XCnt w E)
    with True show ?thesis
      by (simp add: xcnt_xsum xwscan_xsum[OF xwindow_wrel \<pi>, where G = "\<lambda>r e. map_option ANum r"])
  qed simp_all
qed

lemma xrows_xcol [code]:
  "xrows ds \<pi> =
     foldr (\<lambda>(y, s) rs. map (\<lambda>(v, r). (y, v) # r) (zip (xcol s \<pi>) rs)) ds (map (\<lambda>e. []) \<pi>)"
  by (simp add: xrows_def xcol_dcol)


section \<open>Code equations for the lines of the terms and of the invariants\<close>

text \<open>The code equations of the two sections before leave the lines of an obligation, of a
  fallback, of a permission and of a composite term and the value of an invariant as the export
  had them. With them alone, the verdict of an obligation, of a fallback and of a permission
  and the value of an invariant are exported from equations that read the entries of the trace
  by their index, from the head of the list, at every index (\<open>acted_code\<close>, \<open>passed_code\<close>,
  \<open>ob_verdict_code\<close>, \<open>may_verdict_code\<close>, \<open>inv_eval_code\<close> and \<open>ew_eval_code\<close> of
  \<open>TRIEL_Exec\<close>), and the line of a composite term is exported from its definition: the status
  (\<open>status\<close>) asks at every prefix of the trace for the membership of the prefix (\<open>pstep\<close>),
  the membership of a sequence and of an exception asks at every cut of its trace for the
  membership of the two parts (\<open>mem3\<close>, \<open>mem3m\<close>), and every atom tests the order of the times
  of the segment that it is asked about (\<open>is_trace\<close>). This section proves five more code
  equations, each equal to the definition for every argument, and the exported code of these
  functions is that of the equations: \<open>must_line_xmust\<close>, \<open>else_line_xelse\<close>,
  \<open>term_line_xline\<close>, \<open>sinv_eval_xinv\<close> and \<open>composite_line_xcomp\<close>. In the export the first
  two and the last take the place of the definitions of \<open>must_line\<close>, \<open>else_line\<close> and
  \<open>composite_line\<close> (\<open>TRIEL_Exec\<close>), and \<open>sinv_eval_xinv\<close> that of the two equations of
  \<open>sinv_eval\<close> (\<open>TRIEL_Invariants\<close>); none of the four had a code equation proved for it.
  \<open>term_line_xline\<close> takes the place of \<open>term_line_xbreach\<close>, the code equation of
  \<open>term_line\<close> of the section before, which is still proved there but no longer has the
  attribute: what the introduction of the section before says of \<open>term_line_xbreach\<close>, and of
  the obligations, the permissions, the composite terms and the invariants, that they keep the
  equations they have, describes the export before this section. With the five equations the
  exported code no longer holds \<open>acted\<close>, \<open>passed\<close>, \<open>ob_verdict\<close>, \<open>may_verdict\<close>, \<open>inv_eval\<close>
  and \<open>ew_eval\<close> with their code equations named above, nor \<open>window\<close>, \<open>continue_after\<close>,
  \<open>handle_breach\<close>, \<open>else_verdict\<close>, \<open>breach_entry\<close>, \<open>ob_pen_state\<close> and \<open>ob_report\<close>. No other
  equation of the two sections before is replaced. The equations for the obligations, the
  fallbacks, the permissions and the invariants read the trace as a list, from left to right,
  and are what the export runs for every trace. The equation for the composite terms tests
  first that the trace is not empty and in time order (\<open>xordered\<close>); if so it computes the line
  in passes over the trace, one for every part of the term, and if not it is the right side of
  the definition, so that \<open>mem3\<close>, \<open>mem3m\<close>, \<open>ext3\<close> and \<open>status\<close> with \<open>pstep\<close>, \<open>held_upto\<close> and
  \<open>hstep\<close> stay in the export. Nothing is proved here about the time that the exported code
  takes.\<close>

text \<open>The line of an obligation and of a fallback. The definitions ask with a quantifier over
  the indices of the trace whether an entry acts in the window (\<open>acted\<close>) and whether an entry
  lies after the deadline (\<open>passed\<close>), and they find the first entry after the deadline by its
  index (\<open>breach_entry\<close>). \<open>xact\<close> and \<open>xpast\<close> ask the same of the entries of the list
  (\<open>xact_acted\<close>, \<open>xpast_passed\<close>): the entries with an index from 1 on are those of the tail
  (\<open>xtl_ex\<close>). \<open>xwin\<close>, \<open>xobv\<close>, \<open>xcont\<close> and \<open>xhandle\<close> are \<open>window\<close>, \<open>ob_verdict\<close>,
  \<open>continue_after\<close> and \<open>handle_breach\<close> with them. \<open>xpen1 d p es\<close> carries the entry \<open>p\<close>
  before the entries \<open>es\<close> and gives the state of \<open>p\<close> at the first entry that lies after \<open>d\<close>,
  or at the end of the list; with it \<open>xpen\<close> is the state in which the penalties of a breached
  obligation are computed (\<open>xpen_ob_pen_state\<close>). \<open>xmust\<close> and \<open>xelse\<close> are the right sides of
  the definitions of \<open>must_line\<close> and of \<open>else_line\<close> with these parts, with \<open>ob_report\<close> and
  \<open>else_verdict\<close> written out.\<close>

lemma xtl_ex: "(\<exists>e \<in> set (tl \<pi>). P e) \<longleftrightarrow> (\<exists>j. 1 \<le> j \<and> j < length \<pi> \<and> P (\<pi> ! j))"
proof (cases \<pi>)
  case Nil
  then show ?thesis by simp
next
  case (Cons e es)
  have "(\<exists>x \<in> set es. P x) \<longleftrightarrow> (\<exists>j. 1 \<le> j \<and> j < Suc (length es) \<and> P ((e # es) ! j))"
  proof
    assume "\<exists>x \<in> set es. P x"
    then obtain i where "i < length es" "P (es ! i)" by (auto simp: in_set_conv_nth)
    then have "1 \<le> Suc i \<and> Suc i < Suc (length es) \<and> P ((e # es) ! Suc i)" by simp
    then show "\<exists>j. 1 \<le> j \<and> j < Suc (length es) \<and> P ((e # es) ! j)" by blast
  next
    assume "\<exists>j. 1 \<le> j \<and> j < Suc (length es) \<and> P ((e # es) ! j)"
    then obtain j where j: "1 \<le> j" "j < Suc (length es)" "P ((e # es) ! j)" by blast
    then obtain i where "j = Suc i" by (cases j) auto
    with j have "i < length es" "P (es ! i)" by auto
    then show "\<exists>x \<in> set es. P x" using nth_mem by blast
  qed
  with Cons show ?thesis by simp
qed

lemma xset_ex: "(\<exists>e \<in> set \<pi>. P e) \<longleftrightarrow> (\<exists>j < length \<pi>. P (\<pi> ! j))"
  by (metis in_set_conv_nth)

lemma xset_all: "(\<forall>e \<in> set \<pi>. P e) \<longleftrightarrow> (\<forall>j < length \<pi>. P (\<pi> ! j))"
  by (metis in_set_conv_nth)

definition xact :: "'s \<Rightarrow> 'a \<Rightarrow> int option \<Rightarrow> int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> bool" where
  "xact s a lo d \<pi> \<longleftrightarrow> (\<exists>e \<in> set (tl \<pi>). does s a (evt e) \<and> after lo (tstamp e) \<and> tstamp e \<le> d)"

lemma xact_acted: "xact s a lo d \<pi> = acted s a lo d \<pi>"
  by (simp add: xact_def acted_def xtl_ex time_def)

definition xpast :: "int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> bool" where
  "xpast d \<pi> \<longleftrightarrow> (\<exists>e \<in> set \<pi>. d < tstamp e)"

lemma xpast_passed: "xpast d \<pi> = passed d \<pi>"
  by (simp add: xpast_def passed_def xset_ex time_def)

definition xwin :: "'s \<Rightarrow> 'a \<Rightarrow> int option \<Rightarrow> int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> verdict" where
  "xwin s a lo d \<pi> = (if xact s a lo d \<pi> then Fulfilled else if xpast d \<pi> then Breached d else Pending)"

lemma xwin_window: "xwin s a lo d \<pi> = window s a lo d \<pi>"
  by (simp add: xwin_def window_def xact_acted xpast_passed)

definition xobv :: "'s \<Rightarrow> 'a \<Rightarrow> int option \<Rightarrow> int option \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> verdict" where
  "xobv s a lo D \<pi> =
     (case D of
        Some d \<Rightarrow> xwin s a lo d \<pi>
      | None \<Rightarrow> (if \<exists>e \<in> set (tl \<pi>). does s a (evt e) \<and> after lo (tstamp e) then Fulfilled else Pending))"

lemma xobv_ob_verdict: "xobv s a lo D \<pi> = ob_verdict s a lo D \<pi>"
  by (auto simp: xobv_def ob_verdict_def xwin_window xtl_ex time_def split: option.split)

definition xcont :: "int \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> int \<Rightarrow> int \<Rightarrow> ('s, 'p) baction option
    \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> 's continuation" where
  "xcont \<tau>\<^sub>0 s a d \<tau>\<^sub>b h \<pi> =
     (case h of
        Some Terminate \<Rightarrow> Terminated
      | Some (CureBy k) \<Rightarrow> Cure (xwin s a (Some \<tau>\<^sub>b) (\<tau>\<^sub>b + k) \<pi>)
      | Some (EscalateTo s') \<Rightarrow> Escalated s' (xwin s' a (Some \<tau>\<^sub>b) (\<tau>\<^sub>b + (d - \<tau>\<^sub>0)) \<pi>)
      | _ \<Rightarrow> NoContinuation)"

lemma xcont_continue_after: "xcont \<tau>\<^sub>0 s a d \<tau>\<^sub>b h \<pi> = continue_after \<tau>\<^sub>0 s a d \<tau>\<^sub>b h \<pi>"
proof (cases h)
  case None
  then show ?thesis by (simp add: xcont_def)
next
  case (Some x)
  then show ?thesis by (cases x) (simp_all add: xcont_def xwin_window)
qed

definition xhandle :: "int \<Rightarrow> int option \<Rightarrow> 's \<Rightarrow> 'a \<Rightarrow> int \<Rightarrow> ('s, 'p) baction list
    \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> 's status" where
  "xhandle \<tau>\<^sub>0 lo s a d acts \<pi> =
     (case xwin s a lo d \<pi> of
        Fulfilled \<Rightarrow> SFulfilled
      | Pending \<Rightarrow> SPending
      | Breached \<tau>\<^sub>b \<Rightarrow> SBreached \<tau>\<^sub>b (xcont \<tau>\<^sub>0 s a d \<tau>\<^sub>b (cont_of acts) \<pi>))"

lemma xhandle_handle_breach: "xhandle \<tau>\<^sub>0 lo s a d acts \<pi> = handle_breach \<tau>\<^sub>0 lo s a d acts \<pi>"
  by (simp add: xhandle_def handle_breach_def xwin_window xcont_continue_after split: verdict.split)

fun xpen1 :: "int \<Rightarrow> ('n, 'v, int, 's, 'a) entry \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> ('n, 'v) state" where
  "xpen1 d p [] = sta p"
| "xpen1 d p (e # es) = (if d < tstamp e then sta p else xpen1 d e es)"

lemma xpen1_find:
  "xpen1 d p es
    = sta ((p # es) ! (case find (\<lambda>j. d < tstamp (es ! j)) [0..<length es] of Some j \<Rightarrow> j | None \<Rightarrow> length es))"
proof (induction es arbitrary: p)
  case Nil
  show ?case by simp
next
  case (Cons e es)
  show ?case
    by (simp add: xupt_Suc xfind_map Cons.IH del: upt_Suc split: option.split)
qed

definition xpen :: "int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> ('n, 'v) state" where
  "xpen d \<pi> = (case \<pi> of [] \<Rightarrow> st \<pi> 0 | e # es \<Rightarrow> if d < tstamp e then sta e else xpen1 d e es)"

lemma xpen_ob_pen_state: "xpen d \<pi> = ob_pen_state d \<pi>"
proof (cases \<pi>)
  case Nil
  then show ?thesis by (simp add: xpen_def ob_pen_state_def breach_entry_def)
next
  case (Cons e es)
  then show ?thesis
    by (simp add: xpen_def ob_pen_state_def breach_entry_def xpen1_find xupt_Suc xfind_map time_def
        st_def del: upt_Suc split: option.split)
qed

definition xmust :: "int \<Rightarrow> (path, atom) state \<Rightarrow> cterm list \<Rightarrow> ctrace \<Rightarrow> nat
    \<Rightarrow> name \<Rightarrow> act \<Rightarrow> path deadline option \<Rightarrow> path deadline option \<Rightarrow> line" where
  "xmust \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi> i s a D F =
     (case start_of time_of \<tau>\<^sub>0 \<sigma>\<^sub>0 F of
        None \<Rightarrow> LMust (Suc i) s a None SPending []
      | Some b \<Rightarrow>
          (case deadline_of time_of \<tau>\<^sub>0 \<sigma>\<^sub>0 F D of
             None \<Rightarrow> LMust (Suc i) s a None
                       (case xobv s a (lo_of F b) None \<pi> of Fulfilled \<Rightarrow> SFulfilled | _ \<Rightarrow> SPending) []
           | Some d \<Rightarrow>
               (let hs = xhandle b (lo_of F b) s a d (handler_of blk i) \<pi> in
                LMust (Suc i) s a (Some d) hs
                  (case hs of SBreached \<tau> c \<Rightarrow> report_actions num_of (xpen d \<pi>) (handler_of blk i)
                   | _ \<Rightarrow> []))))"

lemma must_line_xmust [code]:
  "must_line \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi> i s a D F = xmust \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi> i s a D F"
  by (simp add: must_line_def xmust_def xobv_ob_verdict xhandle_handle_breach ob_report_def
      xpen_ob_pen_state Let_def split: option.split status.split)

definition xelse :: "int \<Rightarrow> (path, atom) state \<Rightarrow> ctrace \<Rightarrow> nat \<Rightarrow> name \<Rightarrow> act
    \<Rightarrow> path deadline \<Rightarrow> name \<Rightarrow> act \<Rightarrow> path deadline option \<Rightarrow> line" where
  "xelse \<tau>\<^sub>0 \<sigma>\<^sub>0 \<pi> i s a d s' a' D' =
     (case resolve time_of \<tau>\<^sub>0 \<sigma>\<^sub>0 d of
        None \<Rightarrow> LMustElse (Suc i) s a None s' a' None EPending
      | Some e \<Rightarrow>
          (let e' = else_deadline time_of \<sigma>\<^sub>0 e D' in
           LMustElse (Suc i) s a (Some e) s' a' e'
             (if xact s a None e \<pi> then EFulfilled
              else if xpast e \<pi> then EElse e (xobv s' a' (Some e) e' \<pi>)
              else EPending)))"

lemma else_line_xelse [code]:
  "else_line \<tau>\<^sub>0 \<sigma>\<^sub>0 \<pi> i s a d s' a' D' = xelse \<tau>\<^sub>0 \<sigma>\<^sub>0 \<pi> i s a d s' a' D'"
  by (simp add: else_line_def xelse_def else_verdict_def xact_acted xpast_passed xobv_ob_verdict
      Let_def split: option.split)

text \<open>The line of a permission. A permission is exercised by an action of its subject at an
  entry before which its condition holds, which is the entry that \<open>forbidden\<close> describes for the
  prohibition with this subject, action and condition; so the verdict is read from \<open>xbreach\<close>
  of the section before (\<open>may_verdict_xbreach\<close>), which reads the trace once, up to the first
  such entry. \<open>term_line_xline\<close> is \<open>term_line_xbreach\<close> with this verdict in the line of a
  permission.\<close>

lemma may_verdict_xbreach:
  "may_verdict s a c \<pi> = (case xbreach s a c \<pi> of None \<Rightarrow> Pending | Some x \<Rightarrow> Fulfilled)"
proof -
  have "(\<exists>j. 1 \<le> j \<and> j < length \<pi> \<and> does s a (evt (\<pi> ! j)) \<and> eval c (st \<pi> (j - 1)) = Some True)
      \<longleftrightarrow> find (forbidden s a c \<pi>) [0..<length \<pi>] \<noteq> None"
    by (auto simp: find_None_iff forbidden_def)
  then show ?thesis
    by (cases "find (forbidden s a c \<pi>) [0..<length \<pi>]") (simp_all add: may_verdict_def xbreach_find)
qed

lemma term_line_xline [code]:
  "term_line \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi> i =
     (case blk ! i of
        SMust s a D F \<Rightarrow> must_line \<tau>\<^sub>0 \<sigma>\<^sub>0 blk \<pi> i s a D F
      | SMustNot s a c \<Rightarrow>
          (case xbreach s a c \<pi> of
             None \<Rightarrow> LMustNot (Suc i) s a Pending []
           | Some (\<sigma>, \<tau>) \<Rightarrow>
               LMustNot (Suc i) s a (Breached \<tau>) (report_actions num_of \<sigma> (handler_of blk i)))
      | SMay s a c \<Rightarrow> LMay (Suc i) s a (case xbreach s a c \<pi> of None \<Rightarrow> Pending | Some x \<Rightarrow> Fulfilled)
      | SMustElse s a d s' a' D' \<Rightarrow> else_line \<tau>\<^sub>0 \<sigma>\<^sub>0 \<pi> i s a d s' a' D'
      | SOnBreach s acts \<Rightarrow> LOnBreach (Suc i) s (map_option Suc (bound_to blk i s))
      | _ \<Rightarrow> composite_line (Suc i) (benv blk ! i) \<pi>)"
  by (simp add: term_line_xbreach may_verdict_xbreach split: sterm.split)

text \<open>The value of an invariant. \<open>xinv\<close> and \<open>xew\<close> are \<open>inv_eval\<close> and \<open>ew_eval\<close> with the
  quantifiers over the entries of the list instead of over the indices (\<open>xinv_inv_eval\<close>,
  \<open>xew_ew_eval\<close>); for \<open>Next\<close> the second entry is read from the tail of the list.\<close>

definition xinv :: "('n, 'v :: value_order) inv \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> bool option" where
  "xinv \<iota> \<pi> =
     (case \<iota> of
        Always \<phi> \<Rightarrow> (if \<exists>e \<in> set \<pi>. eval \<phi> (sta e) = Some False then Some False else None)
      | Eventually \<phi> \<Rightarrow> (if \<exists>e \<in> set \<pi>. eval \<phi> (sta e) = Some True then Some True else None)
      | Next \<phi> \<Rightarrow> (case tl \<pi> of [] \<Rightarrow> None | e # es \<Rightarrow> eval \<phi> (sta e)))"

lemma xinv_inv_eval: "xinv \<iota> \<pi> = inv_eval \<iota> \<pi>"
proof (cases \<iota>)
  case (Always \<phi>)
  then show ?thesis by (simp add: xinv_def xset_ex st_def)
next
  case (Eventually \<phi>)
  then show ?thesis by (simp add: xinv_def xset_ex st_def)
next
  case (Next \<phi>)
  show ?thesis
  proof (cases \<pi>)
    case Nil
    with Next show ?thesis by (simp add: xinv_def)
  next
    case (Cons x xs)
    with Next show ?thesis by (cases xs) (simp_all add: xinv_def st_def)
  qed
qed

definition xew :: "('n, 'v :: value_order) expr \<Rightarrow> int \<Rightarrow> ('n, 'v, 's, 'a) itrace \<Rightarrow> bool option" where
  "xew \<phi> D \<pi> =
     (if \<exists>e \<in> set \<pi>. tstamp e \<le> D \<and> eval \<phi> (sta e) = Some True then Some True
      else if xpast D \<pi> \<and> (\<forall>e \<in> set \<pi>. tstamp e \<le> D \<longrightarrow> eval \<phi> (sta e) = Some False) then Some False
      else None)"

lemma xew_ew_eval: "xew \<phi> D \<pi> = ew_eval \<phi> D \<pi>"
  by (auto simp: xew_def ew_eval_def xpast_passed xset_ex xset_all time_def st_def)

lemma sinv_eval_xinv [code]:
  "sinv_eval T \<iota> \<pi> =
     (case \<iota> of
        SInv i \<Rightarrow> xinv i \<pi>
      | SEventuallyWithin \<phi> d \<Rightarrow>
          (case resolve T (time \<pi> 0) (st \<pi> 0) d of None \<Rightarrow> None | Some D \<Rightarrow> xew \<phi> D \<pi>))"
  by (cases \<iota>) (simp_all add: xinv_inv_eval xew_ew_eval split: option.split)

text \<open>The line of a composite term. Its three memberships and its status are those of the
  prefixes of the trace, and the definitions give the membership of a prefix through the
  membership of the segments of the trace in the parts of the term. The equation of this
  section computes them in passes over the trace, one for every part of the term: a pass gives
  at every entry \<open>j\<close> the values that the definitions give to the segments that end at \<open>j\<close>,
  joined with \<open>kor\<close> over the entries at which the segments start. The rest of the section
  defines the pass and proves it right on a trace in time order.\<close>

text \<open>The values are three-valued. \<open>xkh b x\<close> reads a three-valued \<open>x\<close> as a Boolean in one of two
  ways: \<open>x\<close> is true, or \<open>x\<close> is not false. Each reading turns \<open>kor\<close> into a disjunction, \<open>kand\<close>
  into a conjunction and \<open>kors\<close> into an existential quantifier, and two values with the same
  two readings are equal (\<open>xkh_eqI\<close>); so an equation between three-valued values is proved as
  an equivalence of Booleans for each of the two readings.\<close>

definition xkh :: "bool \<Rightarrow> bool option \<Rightarrow> bool" where
  "xkh b x \<longleftrightarrow> (if b then x = Some True else x \<noteq> Some False)"

lemma xkh_kor [simp]: "xkh b (kor x y) \<longleftrightarrow> xkh b x \<or> xkh b y"
  by (simp add: xkh_def kor_True_iff kor_False_iff)

lemma xkh_kand [simp]: "xkh b (kand x y) \<longleftrightarrow> xkh b x \<and> xkh b y"
  by (simp add: xkh_def kand_True_iff kand_False_iff)

lemma xkh_Some [simp]: "xkh b (Some v) \<longleftrightarrow> v"
  by (simp add: xkh_def)

lemma xkh_None [simp]: "xkh b None \<longleftrightarrow> \<not> b"
  by (simp add: xkh_def)

lemma xkh_if: "xkh b (if c then x else y) \<longleftrightarrow> (if c then xkh b x else xkh b y)"
  by simp

lemma xkh_kors: "xkh b (kors xs) \<longleftrightarrow> (\<exists>x \<in> set xs. xkh b x)"
  by (simp add: xkh_def kors_True kors_False)

lemma xkh_upt: "xkh b (kors (map f [0..<n])) \<longleftrightarrow> (\<exists>i<n. xkh b (f i))"
  by (auto simp: xkh_kors)

lemma xkh_modes:
  "xkh b (kors (map (\<lambda>(m1, m2). kand (f m1) (h m2))
                    (filter (\<lambda>(m1, m2). mmax m1 m2 = m) (List.product modes modes))))
    \<longleftrightarrow> (\<exists>m1 m2. mmax m1 m2 = m \<and> xkh b (f m1) \<and> xkh b (h m2))"
proof -
  have "xkh b (kors (map (\<lambda>(m1, m2). kand (f m1) (h m2))
                    (filter (\<lambda>(m1, m2). mmax m1 m2 = m) (List.product modes modes))))
      \<longleftrightarrow> (\<exists>p \<in> set (filter (\<lambda>(m1, m2). mmax m1 m2 = m) (List.product modes modes)).
             case p of (m1, m2) \<Rightarrow> xkh b (f m1) \<and> xkh b (h m2))"
    by (auto simp: xkh_kors)
  then show ?thesis unfolding ex_mode_pairs by auto
qed

lemma xkh_kappa:
  "xkh b (kors (map f (filter (\<lambda>r'. kappa r' = r) [Done, Interrupted, Violated])))
    \<longleftrightarrow> (\<exists>r'. kappa r' = r \<and> xkh b (f r'))"
  unfolding kappa_exists by (auto simp: xkh_kors)

lemma xkh_eqI:
  assumes "\<And>b. xkh b x = xkh b y"
  shows "x = y"
proof -
  have "(x = Some True) = (y = Some True)" using assms[of True] by (simp add: xkh_def)
  moreover have "(x = Some False) = (y = Some False)" using assms[of False] by (simp add: xkh_def)
  ultimately show ?thesis by (cases x; cases y) auto
qed

lemma xkh_fold: "xkh b (fold (\<lambda>t h. kor h (g t)) ts c) \<longleftrightarrow> xkh b c \<or> (\<exists>t \<in> set ts. xkh b (g t))"
  by (induction ts arbitrary: c) auto

text \<open>The definitions of the membership of a sequence and of an exception, read with \<open>xkh\<close>;
  and membership is membership with some mode (\<open>xmem3\<close>).\<close>

lemma xkh_mem3_then:
  "xkh b (mem3 (TThen t u) \<rho> r) \<longleftrightarrow>
     (\<exists>i<length \<rho>. xkh b (mem3 t (take (Suc i) \<rho>) Done) \<and> xkh b (mem3 u (drop i \<rho>) r))
     \<or> (r \<noteq> Done \<and> xkh b (mem3 t \<rho> r))"
  by (auto simp: xkh_upt)

lemma xkh_mem3m_then:
  "xkh b (mem3m (TThen t u) \<rho> r m) \<longleftrightarrow>
     (\<exists>i<length \<rho> - 1. xkh b (mem3 t (take (Suc i) \<rho>) Done) \<and> xkh b (mem3m u (drop i \<rho>) r m))
     \<or> (\<rho> \<noteq> [] \<and> (\<exists>m1 m2. mmax m1 m2 = m \<and> xkh b (mem3m t \<rho> Done m1)
                                 \<and> xkh b (mem3m u [last \<rho>] r m2)))
     \<or> (r \<noteq> Done \<and> xkh b (mem3m t \<rho> r m))"
  by (auto simp: xkh_upt xkh_modes)

lemma xkh_ext3_then:
  "xkh b (ext3 (TThen t u) \<rho>) \<longleftrightarrow>
     xkh b (ext3 t \<rho>)
     \<or> (\<exists>i<length \<rho>. xkh b (mem3 t (take (Suc i) \<rho>) Done) \<and> xkh b (ext3 u (drop i \<rho>)))"
  by (auto simp: xkh_upt)

lemma xkh_mem3_unless:
  "xkh b (mem3 (TUnless t c u) \<rho> r) \<longleftrightarrow>
     (xkh b (mem3 t \<rho> r) \<and> (\<forall>i<length \<rho> - 1. eval c (st \<rho> i) \<noteq> Some True))
     \<or> (\<exists>i<length \<rho>. first_at c \<rho> i \<and> xkh b (ext3 t (take (Suc i) \<rho>))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3 u (drop i \<rho>) r')))"
  unfolding mem3.simps xkh_kor xkh_kand xkh_if xkh_upt xkh_kappa xkh_Some by auto

lemma xkh_mem3m_unless:
  "xkh b (mem3m (TUnless t c u) \<rho> r m) \<longleftrightarrow>
     (xkh b (mem3m t \<rho> r m) \<and> (\<forall>i<length \<rho> - 1. eval c (st \<rho> i) \<noteq> Some True))
     \<or> (\<exists>i<length \<rho>. first_at c \<rho> i \<and> xkh b (ext3 t (take (Suc i) \<rho>))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (drop i \<rho>) r' m)))"
  unfolding mem3m.simps xkh_kor xkh_kand xkh_if xkh_upt xkh_kappa xkh_Some by auto

lemma xmem3: "xkh b (mem3 t \<rho> r) \<longleftrightarrow> (\<exists>m. xkh b (mem3m t \<rho> r m))"
proof (induction t arbitrary: \<rho> r)
  case (TMust s a)
  show ?case by auto
next
  case (TMay s a c)
  show ?case by auto
next
  case (TMustNot s a c)
  show ?case by auto
next
  case (TThen t u)
  have l: "take (Suc (length \<rho> - 1)) \<rho> = \<rho> \<and> drop (length \<rho> - 1) \<rho> = [last \<rho>]" if "\<rho> \<noteq> []"
    using that by (cases \<rho> rule: rev_cases) simp_all
  have s: "(\<exists>i<length \<rho>. P i) \<longleftrightarrow> (\<exists>i<length \<rho> - 1. P i) \<or> (\<rho> \<noteq> [] \<and> P (length \<rho> - 1))" for P
    by (cases \<rho>) (auto simp: less_Suc_eq)
  let ?R = "(\<exists>i<length \<rho> - 1. (\<exists>m1. xkh b (mem3m t (take (Suc i) \<rho>) Done m1))
                                    \<and> (\<exists>m. xkh b (mem3m u (drop i \<rho>) r m)))
            \<or> (\<rho> \<noteq> [] \<and> (\<exists>m1. xkh b (mem3m t \<rho> Done m1)) \<and> (\<exists>m2. xkh b (mem3m u [last \<rho>] r m2)))
            \<or> (r \<noteq> Done \<and> (\<exists>m. xkh b (mem3m t \<rho> r m)))"
  have L: "xkh b (mem3 (TThen t u) \<rho> r) \<longleftrightarrow> ?R"
    unfolding xkh_mem3_then s using l by (auto simp: TThen.IH)
  have R: "(\<exists>m. xkh b (mem3m (TThen t u) \<rho> r m)) \<longleftrightarrow> ?R"
    unfolding xkh_mem3m_then TThen.IH by blast
  show ?case unfolding L R ..
next
  case (TOr t u)
  show ?case by (auto simp: TOr.IH)
next
  case (TUnless t c u)
  show ?case unfolding xkh_mem3_unless xkh_mem3m_unless by (auto simp: TUnless.IH)
next
  case (TAnd t u)
  show ?case by simp
next
  case (TIf c t u)
  show ?case by (auto simp: TIf.IH)
next
  case TSkip
  show ?case by auto
qed

text \<open>\<open>xcut \<pi> k j\<close> is the segment of \<open>\<pi>\<close> from entry \<open>k\<close> to entry \<open>j\<close>, both included. A
  prefix and a suffix of a segment are segments (\<open>xcut_take\<close>, \<open>xcut_drop\<close>), and a segment of
  a trace in time order is a trace (\<open>xcut_trace\<close>).\<close>

definition xcut :: "'e list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> 'e list" where
  "xcut \<pi> k j = drop k (take (Suc j) \<pi>)"

lemma xcut_length: "k \<le> j \<Longrightarrow> j < length \<pi> \<Longrightarrow> length (xcut \<pi> k j) = Suc (j - k)"
  by (simp add: xcut_def)

lemma xcut_nth: "k + i \<le> j \<Longrightarrow> j < length \<pi> \<Longrightarrow> xcut \<pi> k j ! i = \<pi> ! (k + i)"
  by (simp add: xcut_def)

lemma xcut_take: "k + i \<le> j \<Longrightarrow> j < length \<pi> \<Longrightarrow> take (Suc i) (xcut \<pi> k j) = xcut \<pi> k (k + i)"
  by (simp add: xcut_def take_drop min_def add.commute)

lemma xcut_drop: "drop i (xcut \<pi> k j) = xcut \<pi> (k + i) j"
  by (simp add: xcut_def add.commute)

lemma xcut_one: "j < length \<pi> \<Longrightarrow> xcut \<pi> j j = [\<pi> ! j]"
  by (simp add: xcut_def take_Suc_conv_app_nth)

lemma xcut_zero: "xcut \<pi> 0 j = take (Suc j) \<pi>"
  by (simp add: xcut_def)

lemma xcut_last:
  assumes "k \<le> j" "j < length \<pi>"
  shows "last (xcut \<pi> k j) = \<pi> ! j"
proof -
  have l: "length (xcut \<pi> k j) = Suc (j - k)" using assms by (rule xcut_length)
  then have "xcut \<pi> k j \<noteq> []" by auto
  then have "last (xcut \<pi> k j) = xcut \<pi> k j ! (j - k)" using l by (simp add: last_conv_nth)
  also have "\<dots> = \<pi> ! j" using assms by (simp add: xcut_nth)
  finally show ?thesis .
qed

lemma xcut_st: "k + i \<le> j \<Longrightarrow> j < length \<pi> \<Longrightarrow> st (xcut \<pi> k j) i = st \<pi> (k + i)"
  by (simp add: st_def xcut_nth)

lemma xcut_trace:
  assumes "sorted (map tstamp \<pi>)" "k \<le> j" "j < length \<pi>"
  shows "is_trace (xcut \<pi> k j)"
proof -
  have "sorted (drop k (take (Suc j) (map tstamp \<pi>)))"
    by (intro sorted_wrt_drop sorted_wrt_take assms(1))
  then have "sorted (map tstamp (xcut \<pi> k j))" by (simp add: xcut_def drop_map take_map)
  moreover have "xcut \<pi> k j \<noteq> []" using xcut_length[OF assms(2,3)] by auto
  ultimately show ?thesis by (simp add: is_trace_def)
qed

lemma xshift_ex: "(\<exists>i<n. P (k + i)) \<longleftrightarrow> (\<exists>p::nat. k \<le> p \<and> p < k + n \<and> P p)"
proof
  assume "\<exists>i<n. P (k + i)"
  then obtain i where "i < n" "P (k + i)" by blast
  then have "k \<le> k + i \<and> k + i < k + n \<and> P (k + i)" by simp
  then show "\<exists>p. k \<le> p \<and> p < k + n \<and> P p" by blast
next
  assume "\<exists>p. k \<le> p \<and> p < k + n \<and> P p"
  then obtain p where p: "k \<le> p" "p < k + n" "P p" by blast
  then have "p - k < n \<and> P (k + (p - k))" by simp
  then show "\<exists>i<n. P (k + i)" by blast
qed

lemma xshift_all: "(\<forall>i<n. P (k + i)) \<longleftrightarrow> (\<forall>p::nat. k \<le> p \<and> p < k + n \<longrightarrow> P p)"
  using xshift_ex[of n "\<lambda>p. \<not> P p" k] by blast

text \<open>The sequence and the exception on a segment: the cuts of the segment are entries of the
  trace.\<close>

lemma xcut_then:
  assumes "k \<le> j" "j < length \<pi>"
  shows "xkh b (mem3m (TThen t u) (xcut \<pi> k j) r m) \<longleftrightarrow>
     (\<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> xkh b (mem3m u (xcut \<pi> l j) r m))
     \<or> (\<exists>m1 m2. mmax m1 m2 = m \<and> xkh b (mem3m t (xcut \<pi> k j) Done m1)
                  \<and> xkh b (mem3m u [\<pi> ! j] r m2))
     \<or> (r \<noteq> Done \<and> xkh b (mem3m t (xcut \<pi> k j) r m))"
proof -
  let ?\<rho> = "xcut \<pi> k j"
  have l: "length ?\<rho> - 1 = j - k" using assms by (simp add: xcut_length)
  have ne: "?\<rho> \<noteq> []" using xcut_length[OF assms] by auto
  have la: "last ?\<rho> = \<pi> ! j" using assms by (rule xcut_last)
  have "(\<exists>i<j - k. xkh b (mem3 t (take (Suc i) ?\<rho>) Done) \<and> xkh b (mem3m u (drop i ?\<rho>) r m))
      \<longleftrightarrow> (\<exists>i<j - k. xkh b (mem3 t (xcut \<pi> k (k + i)) Done) \<and> xkh b (mem3m u (xcut \<pi> (k + i) j) r m))"
    using assms by (auto simp: xcut_take xcut_drop)
  also have "\<dots> \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l < k + (j - k) \<and> xkh b (mem3 t (xcut \<pi> k l) Done)
                          \<and> xkh b (mem3m u (xcut \<pi> l j) r m))"
    by (rule xshift_ex)
  finally have A: "(\<exists>i<j - k. xkh b (mem3 t (take (Suc i) ?\<rho>) Done) \<and> xkh b (mem3m u (drop i ?\<rho>) r m))
      \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> xkh b (mem3m u (xcut \<pi> l j) r m))"
    using assms by simp
  show ?thesis unfolding xkh_mem3m_then l la A using ne by simp
qed

lemma xcut_then_ext:
  assumes "k \<le> j" "j < length \<pi>"
  shows "xkh b (ext3 (TThen t u) (xcut \<pi> k j)) \<longleftrightarrow>
     xkh b (ext3 t (xcut \<pi> k j))
     \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> xkh b (ext3 u (xcut \<pi> l j)))"
proof -
  let ?\<rho> = "xcut \<pi> k j"
  have l: "length ?\<rho> = Suc (j - k)" using assms by (rule xcut_length)
  have "(\<exists>i<Suc (j - k). xkh b (mem3 t (take (Suc i) ?\<rho>) Done) \<and> xkh b (ext3 u (drop i ?\<rho>)))
      \<longleftrightarrow> (\<exists>i<Suc (j - k). xkh b (mem3 t (xcut \<pi> k (k + i)) Done) \<and> xkh b (ext3 u (xcut \<pi> (k + i) j)))"
    using assms by (auto simp: xcut_take xcut_drop)
  also have "\<dots> \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l < k + Suc (j - k) \<and> xkh b (mem3 t (xcut \<pi> k l) Done)
                          \<and> xkh b (ext3 u (xcut \<pi> l j)))"
    by (rule xshift_ex)
  finally have A: "(\<exists>i<Suc (j - k). xkh b (mem3 t (take (Suc i) ?\<rho>) Done) \<and> xkh b (ext3 u (drop i ?\<rho>)))
      \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l \<le> j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> xkh b (ext3 u (xcut \<pi> l j)))"
    using assms by (simp add: less_Suc_eq_le)
  show ?thesis unfolding xkh_ext3_then l A ..
qed

lemma xcut_unless:
  assumes "k \<le> j" "j < length \<pi>"
  shows "xkh b (mem3m (TUnless t c u) (xcut \<pi> k j) r m) \<longleftrightarrow>
     (xkh b (mem3m t (xcut \<pi> k j) r m) \<and> (\<forall>p. k \<le> p \<and> p < j \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True))
     \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> eval c (st \<pi> l) = Some True
            \<and> (\<forall>p. k \<le> p \<and> p < l \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)
            \<and> xkh b (ext3 t (xcut \<pi> k l))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> l j) r' m)))"
proof -
  let ?\<rho> = "xcut \<pi> k j"
  have l: "length ?\<rho> = Suc (j - k)" using assms by (rule xcut_length)
  have "(\<forall>i<j - k. eval c (st ?\<rho> i) \<noteq> Some True) \<longleftrightarrow> (\<forall>i<j - k. eval c (st \<pi> (k + i)) \<noteq> Some True)"
    using assms by (auto simp: xcut_st)
  also have "\<dots> \<longleftrightarrow> (\<forall>p. k \<le> p \<and> p < k + (j - k) \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)"
    by (rule xshift_all)
  finally have A: "(\<forall>i<j - k. eval c (st ?\<rho> i) \<noteq> Some True)
      \<longleftrightarrow> (\<forall>p. k \<le> p \<and> p < j \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)"
    using assms by simp
  have f: "first_at c ?\<rho> i \<longleftrightarrow> eval c (st \<pi> (k + i)) = Some True
             \<and> (\<forall>p. k \<le> p \<and> p < k + i \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)" if "i < Suc (j - k)" for i
  proof -
    have "(\<forall>i'<i. eval c (st ?\<rho> i') \<noteq> Some True) \<longleftrightarrow> (\<forall>i'<i. eval c (st \<pi> (k + i')) \<noteq> Some True)"
      using assms that by (auto simp: xcut_st)
    also have "\<dots> \<longleftrightarrow> (\<forall>p. k \<le> p \<and> p < k + i \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)"
      by (rule xshift_all)
    finally show ?thesis using assms that by (simp add: first_at_def xcut_st)
  qed
  have "(\<exists>i<Suc (j - k). first_at c ?\<rho> i \<and> xkh b (ext3 t (take (Suc i) ?\<rho>))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (drop i ?\<rho>) r' m)))
      \<longleftrightarrow> (\<exists>i<Suc (j - k). eval c (st \<pi> (k + i)) = Some True
            \<and> (\<forall>p. k \<le> p \<and> p < k + i \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)
            \<and> xkh b (ext3 t (xcut \<pi> k (k + i)))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> (k + i) j) r' m)))"
    using assms by (auto simp: f xcut_take xcut_drop)
  also have "\<dots> \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l < k + Suc (j - k) \<and> eval c (st \<pi> l) = Some True
            \<and> (\<forall>p. k \<le> p \<and> p < l \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)
            \<and> xkh b (ext3 t (xcut \<pi> k l))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> l j) r' m)))"
    by (rule xshift_ex)
  finally have B: "(\<exists>i<Suc (j - k). first_at c ?\<rho> i \<and> xkh b (ext3 t (take (Suc i) ?\<rho>))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (drop i ?\<rho>) r' m)))
      \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l \<le> j \<and> eval c (st \<pi> l) = Some True
            \<and> (\<forall>p. k \<le> p \<and> p < l \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)
            \<and> xkh b (ext3 t (xcut \<pi> k l))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> l j) r' m)))"
    using assms by (simp add: less_Suc_eq_le)
  have l1: "length ?\<rho> - 1 = j - k" using l by simp
  show ?thesis unfolding xkh_mem3m_unless l1 A unfolding l B ..
qed

text \<open>The atoms, the extension of an exception and the conditional on a segment. A segment of a
  trace in time order is a trace, so the test of the order of the times in the definitions of
  the atoms holds and is gone from the right sides.\<close>

lemma xcut_must:
  assumes "sorted (map tstamp \<pi>)" "k \<le> j" "j < length \<pi>"
  shows "mem3m (TMust s a) (xcut \<pi> k j) r m
           = Some (k < j \<and> does s a (evt (\<pi> ! j)) \<and> r = Done \<and> m = Exec)"
    and "ext3 (TMust s a) (xcut \<pi> k j) = Some True"
  using assms by (auto simp: xcut_trace xcut_length xcut_last)

lemma xcut_may:
  assumes "sorted (map tstamp \<pi>)" "k \<le> j" "j < length \<pi>"
  shows "mem3m (TMay s a c) (xcut \<pi> k j) r m
           = Some (r = Done \<and> (if k = j then m = Inst
                                else m = Exec \<and> does s a (evt (\<pi> ! j)) \<and> eval c (st \<pi> (j - 1)) = Some True))"
    and "ext3 (TMay s a c) (xcut \<pi> k j) = (if eval c (st \<pi> j) = Some True then Some True else None)"
proof -
  let ?\<rho> = "xcut \<pi> k j"
  have l: "length ?\<rho> = Suc (j - k)" using assms(2,3) by (rule xcut_length)
  have t: "is_trace ?\<rho>" using assms by (rule xcut_trace)
  have la: "last ?\<rho> = \<pi> ! j" using assms(2,3) by (rule xcut_last)
  have "st ?\<rho> (j - k) = st \<pi> (k + (j - k))" using assms by (intro xcut_st) simp_all
  then have e: "st ?\<rho> (length ?\<rho> - 1) = st \<pi> j" using assms l by simp
  show "ext3 (TMay s a c) ?\<rho> = (if eval c (st \<pi> j) = Some True then Some True else None)"
    unfolding ext3.simps e using t by simp
  have n: "length ?\<rho> = 1 \<longleftrightarrow> k = j" using l assms by auto
  have n1: "1 \<le> length ?\<rho> - 1 \<longleftrightarrow> k < j" using l assms by auto
  have p: "st ?\<rho> (length ?\<rho> - 2) = st \<pi> (j - 1)" if "k < j"
  proof -
    have "st ?\<rho> (j - k - 1) = st \<pi> (k + (j - k - 1))" using assms that by (intro xcut_st) simp_all
    then show ?thesis using that l by simp
  qed
  show "mem3m (TMay s a c) ?\<rho> r m
           = Some (r = Done \<and> (if k = j then m = Inst
                                else m = Exec \<and> does s a (evt (\<pi> ! j)) \<and> eval c (st \<pi> (j - 1)) = Some True))"
    unfolding mem3m.simps mem3.simps n n1 la using t p assms(2) by auto
qed

lemma xcut_forbidden:
  assumes "k + i \<le> j" "j < length \<pi>"
  shows "forbidden s a c (xcut \<pi> k j) i \<longleftrightarrow> 1 \<le> i \<and> forbidden s a c \<pi> (k + i)"
proof (cases i)
  case 0
  then show ?thesis by (simp add: forbidden_def)
next
  case (Suc i')
  have "xcut \<pi> k j ! Suc i' = \<pi> ! (k + Suc i')" using assms Suc by (intro xcut_nth) simp_all
  moreover have "st (xcut \<pi> k j) i' = st \<pi> (k + i')" using assms Suc by (intro xcut_st) simp_all
  moreover have "length (xcut \<pi> k j) = Suc (j - k)" using assms by (intro xcut_length) simp_all
  ultimately show ?thesis using assms Suc by (auto simp: forbidden_def)
qed

lemma xcut_mustnot:
  assumes "sorted (map tstamp \<pi>)" "k \<le> j" "j < length \<pi>"
  shows "mem3m (TMustNot s a c) (xcut \<pi> k j) r m
           = Some (if r = Done then k = j \<and> m = Held
                   else r = Violated \<and> m = Exec \<and> k < j \<and> forbidden s a c \<pi> j
                        \<and> (\<forall>p. k < p \<and> p < j \<longrightarrow> \<not> forbidden s a c \<pi> p))"
    and "ext3 (TMustNot s a c) (xcut \<pi> k j)
           = (if \<exists>p. k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p then Some False
              else if eval c (st \<pi> j) = Some True then Some True else None)"
proof -
  let ?\<rho> = "xcut \<pi> k j"
  have l: "length ?\<rho> = Suc (j - k)" using assms(2,3) by (rule xcut_length)
  have t: "is_trace ?\<rho>" using assms by (rule xcut_trace)
  have "st ?\<rho> (j - k) = st \<pi> (k + (j - k))" using assms by (intro xcut_st) simp_all
  then have e: "st ?\<rho> (length ?\<rho> - 1) = st \<pi> j" using assms l by simp
  have f: "forbidden s a c ?\<rho> i \<longleftrightarrow> 1 \<le> i \<and> forbidden s a c \<pi> (k + i)" if "i < Suc (j - k)" for i
    using assms that by (intro xcut_forbidden) simp_all
  have "forbidden s a c ?\<rho> (j - k) \<longleftrightarrow> 1 \<le> j - k \<and> forbidden s a c \<pi> (k + (j - k))"
    by (rule f) simp
  then have f1: "forbidden s a c ?\<rho> (length ?\<rho> - 1) \<longleftrightarrow> k < j \<and> forbidden s a c \<pi> j"
    using assms l by auto
  have "(\<forall>i \<in> set [0..<length ?\<rho> - 1]. \<not> forbidden s a c ?\<rho> i) \<longleftrightarrow> (\<forall>i<j - k. \<not> forbidden s a c ?\<rho> i)"
    by (auto simp: l)
  also have "\<dots> \<longleftrightarrow> (\<forall>i<j - k. \<not> (1 \<le> i \<and> forbidden s a c \<pi> (k + i)))"
    using f by auto
  also have "\<dots> \<longleftrightarrow> (\<forall>p. k \<le> p \<and> p < k + (j - k) \<longrightarrow> \<not> (1 \<le> p - k \<and> forbidden s a c \<pi> p))"
    using xshift_all[of "j - k" "\<lambda>p. \<not> (1 \<le> p - k \<and> forbidden s a c \<pi> p)" k] by simp
  also have "\<dots> \<longleftrightarrow> (\<forall>p. k < p \<and> p < j \<longrightarrow> \<not> forbidden s a c \<pi> p)"
    using assms by (auto simp: Suc_le_eq)
  finally have f2: "(\<forall>i \<in> set [0..<length ?\<rho> - 1]. \<not> forbidden s a c ?\<rho> i)
      \<longleftrightarrow> (\<forall>p. k < p \<and> p < j \<longrightarrow> \<not> forbidden s a c \<pi> p)" .
  have "(\<exists>i \<in> set [0..<length ?\<rho>]. forbidden s a c ?\<rho> i) \<longleftrightarrow> (\<exists>i<Suc (j - k). forbidden s a c ?\<rho> i)"
    unfolding l set_upt Bex_def atLeastLessThan_iff by simp
  also have "\<dots> \<longleftrightarrow> (\<exists>i<Suc (j - k). 1 \<le> i \<and> forbidden s a c \<pi> (k + i))"
    using f by auto
  also have "\<dots> \<longleftrightarrow> (\<exists>p. k \<le> p \<and> p < k + Suc (j - k) \<and> 1 \<le> p - k \<and> forbidden s a c \<pi> p)"
    using xshift_ex[of "Suc (j - k)" "\<lambda>p. 1 \<le> p - k \<and> forbidden s a c \<pi> p" k] by simp
  also have "\<dots> \<longleftrightarrow> (\<exists>p. k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p)"
  proof
    assume "\<exists>p. k \<le> p \<and> p < k + Suc (j - k) \<and> 1 \<le> p - k \<and> forbidden s a c \<pi> p"
    then obtain p where "k \<le> p" "p < k + Suc (j - k)" "1 \<le> p - k" "forbidden s a c \<pi> p" by blast
    then have "k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p" using assms(2) by auto
    then show "\<exists>p. k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p" by blast
  next
    assume "\<exists>p. k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p"
    then obtain p where "k < p" "p \<le> j" "forbidden s a c \<pi> p" by blast
    then have "k \<le> p \<and> p < k + Suc (j - k) \<and> 1 \<le> p - k \<and> forbidden s a c \<pi> p" using assms(2) by auto
    then show "\<exists>p. k \<le> p \<and> p < k + Suc (j - k) \<and> 1 \<le> p - k \<and> forbidden s a c \<pi> p" by blast
  qed
  finally have f3: "(\<exists>i \<in> set [0..<length ?\<rho>]. forbidden s a c ?\<rho> i)
      \<longleftrightarrow> (\<exists>p. k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p)" .
  have n: "length ?\<rho> = 1 \<longleftrightarrow> k = j" using l assms by auto
  show "ext3 (TMustNot s a c) ?\<rho>
           = (if \<exists>p. k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p then Some False
              else if eval c (st \<pi> j) = Some True then Some True else None)"
    unfolding ext3.simps f3 e using t by simp
  show "mem3m (TMustNot s a c) ?\<rho> r m
           = Some (if r = Done then k = j \<and> m = Held
                   else r = Violated \<and> m = Exec \<and> k < j \<and> forbidden s a c \<pi> j
                        \<and> (\<forall>p. k < p \<and> p < j \<longrightarrow> \<not> forbidden s a c \<pi> p))"
    unfolding mem3m.simps mem3.simps f1 f2 n using t by auto
qed

lemma xcut_unless_ext:
  assumes "sorted (map tstamp \<pi>)" "k \<le> j" "j < length \<pi>"
  shows "ext3 (TUnless t c u) (xcut \<pi> k j) = None"
  using xcut_trace[OF assms] by simp

lemma xcut_if:
  assumes "k \<le> j" "j < length \<pi>"
  shows "mem3m (TIf c t u) (xcut \<pi> k j) r m
           = (if eval c (st \<pi> k) = Some True then mem3m t (xcut \<pi> k j) r m else mem3m u (xcut \<pi> k j) r m)"
    and "ext3 (TIf c t u) (xcut \<pi> k j)
           = (if eval c (st \<pi> k) = Some True then ext3 t (xcut \<pi> k j) else ext3 u (xcut \<pi> k j))"
proof -
  have "st (xcut \<pi> k j) 0 = st \<pi> (k + 0)" using assms by (intro xcut_st) simp_all
  moreover have "xcut \<pi> k j \<noteq> []" using xcut_length[OF assms] by auto
  ultimately show "mem3m (TIf c t u) (xcut \<pi> k j) r m
           = (if eval c (st \<pi> k) = Some True then mem3m t (xcut \<pi> k j) r m else mem3m u (xcut \<pi> k j) r m)"
    and "ext3 (TIf c t u) (xcut \<pi> k j)
           = (if eval c (st \<pi> k) = Some True then ext3 t (xcut \<pi> k j) else ext3 u (xcut \<pi> k j))"
    by simp_all
qed

text \<open>A table holds one value for every outcome and mode (\<open>xmk\<close>, \<open>xget\<close>). At every entry a
  pass gives two tables and two values, read with \<open>xS\<close>, \<open>xI\<close>, \<open>xX\<close> and \<open>xY\<close>. \<open>xany\<close>
  joins the three modes of a row of a table, which gives membership from membership with a mode
  (\<open>xany_mem3m\<close>); \<open>xmm\<close> joins two rows as the definition of the sequence joins the modes of
  its two parts with \<open>mmax\<close>, and \<open>xkap\<close> maps the outcomes of the handler of an exception as
  \<open>kappa\<close> does.\<close>

definition xmk :: "(outcome \<Rightarrow> mode \<Rightarrow> 'x) \<Rightarrow> ('x \<times> 'x \<times> 'x) \<times> ('x \<times> 'x \<times> 'x) \<times> ('x \<times> 'x \<times> 'x)" where
  "xmk f = ((f Done Inst, f Done Exec, f Done Held),
            (f Interrupted Inst, f Interrupted Exec, f Interrupted Held),
            (f Violated Inst, f Violated Exec, f Violated Held))"

definition xget :: "('x \<times> 'x \<times> 'x) \<times> ('x \<times> 'x \<times> 'x) \<times> ('x \<times> 'x \<times> 'x) \<Rightarrow> outcome \<Rightarrow> mode \<Rightarrow> 'x" where
  "xget v r m = (case v of (d, i, w) \<Rightarrow>
     (case (case r of Done \<Rightarrow> d | Interrupted \<Rightarrow> i | Violated \<Rightarrow> w) of (x, y, h) \<Rightarrow>
        (case m of Inst \<Rightarrow> x | Exec \<Rightarrow> y | Held \<Rightarrow> h)))"

lemma xget_xmk [simp]: "xget (xmk f) r m = f r m"
  by (cases r; cases m) (simp_all add: xget_def xmk_def)

definition xS :: "'a \<times> 'b \<times> 'c \<times> 'd \<Rightarrow> 'a" where "xS p = fst p"
definition xI :: "'a \<times> 'b \<times> 'c \<times> 'd \<Rightarrow> 'b" where "xI p = fst (snd p)"
definition xX :: "'a \<times> 'b \<times> 'c \<times> 'd \<Rightarrow> 'c" where "xX p = fst (snd (snd p))"
definition xY :: "'a \<times> 'b \<times> 'c \<times> 'd \<Rightarrow> 'd" where "xY p = snd (snd (snd p))"

lemma xS_simp [simp]: "xS (a, b, c, d) = a" by (simp add: xS_def)
lemma xI_simp [simp]: "xI (a, b, c, d) = b" by (simp add: xI_def)
lemma xX_simp [simp]: "xX (a, b, c, d) = c" by (simp add: xX_def)
lemma xY_simp [simp]: "xY (a, b, c, d) = d" by (simp add: xY_def)

lemma xex_mode: "(\<exists>m. P m) \<longleftrightarrow> P Inst \<or> P Exec \<or> P Held"
  by (metis mode.exhaust)

lemma xex_outcome: "(\<exists>r. P r) \<longleftrightarrow> P Done \<or> P Interrupted \<or> P Violated"
  by (metis outcome.exhaust)

definition xany :: "(mode \<Rightarrow> bool option) \<Rightarrow> bool option" where
  "xany f = kor (f Inst) (kor (f Exec) (f Held))"

lemma xkh_xany [simp]: "xkh b (xany f) \<longleftrightarrow> (\<exists>m. xkh b (f m))"
  by (simp add: xany_def xex_mode)

lemma xany_mem3m: "xany (mem3m t \<rho> r) = mem3 t \<rho> r"
  by (rule xkh_eqI) (simp add: xmem3)

definition xmm :: "(mode \<Rightarrow> bool option) \<Rightarrow> (mode \<Rightarrow> bool option) \<Rightarrow> mode \<Rightarrow> bool option" where
  "xmm f h m = (case m of Inst \<Rightarrow> kand (f Inst) (h Inst)
     | Exec \<Rightarrow> kor (kand (f Inst) (h Exec)) (kand (f Exec) (kor (h Inst) (h Exec)))
     | Held \<Rightarrow> kor (kand (f Held) (xany h)) (kand (kor (f Inst) (f Exec)) (h Held)))"

lemma xkh_xmm [simp]:
  "xkh b (xmm f h m) \<longleftrightarrow> (\<exists>m1 m2. mmax m1 m2 = m \<and> xkh b (f m1) \<and> xkh b (h m2))"
  by (cases m) (auto simp: xmm_def xex_mode mmax_def)

definition xkap :: "(outcome \<Rightarrow> bool option) \<Rightarrow> outcome \<Rightarrow> bool option" where
  "xkap f r = (case r of Done \<Rightarrow> Some False | Interrupted \<Rightarrow> kor (f Done) (f Interrupted)
     | Violated \<Rightarrow> f Violated)"

lemma xkh_xkap [simp]: "xkh b (xkap f r) \<longleftrightarrow> (\<exists>r'. kappa r' = r \<and> xkh b (f r'))"
  by (cases r) (auto simp: xkap_def xex_outcome)

text \<open>The scan of the weights. A pass takes two more lists, with one element for every entry of
  the trace: the weights \<open>w\<close>, three-valued, and the marks \<open>z\<close>. The weight of entry \<open>k\<close> is the
  value with which the segments that start at \<open>k\<close> count, and a mark at entry \<open>p\<close> removes the
  segments that start at \<open>p\<close> or before it and end after it: \<open>xlive z k j\<close> says that the start
  \<open>k\<close> is not removed for the end \<open>j\<close>. \<open>xlf\<close> reads a list of weights, marks and flags once and
  gives at every entry \<open>j\<close> the weights, joined with \<open>kor\<close>, of the starts before \<open>j\<close> that are
  not removed for \<open>j\<close> and have no flag strictly between them and \<open>j\<close> (\<open>xlf_spec\<close>, \<open>xnof\<close>);
  the flags are the forbidden actions of a prohibition. The second equation of \<open>xlf\<close> takes the
  value that it carries to the next entry apart by cases. This changes nothing in the list that
  it gives (\<open>xlf_Cons\<close>) and is there for the exported code, which with it computes the carried
  value at every entry and does not keep it for later. \<open>xlv\<close> is the scan without flags.\<close>

fun xlf :: "bool option \<Rightarrow> (bool option \<times> bool \<times> bool) list \<Rightarrow> bool option list" where
  "xlf c [] = []"
| "xlf c ((w, z, f) # es) =
     (case (if z then Some False else kor w (if f then Some False else c)) of
        None \<Rightarrow> c # xlf None es
      | Some b \<Rightarrow> c # xlf (Some b) es)"

lemma xlf_Cons:
  "xlf c ((w, z, f) # es) = c # xlf (if z then Some False else kor w (if f then Some False else c)) es"
proof (cases "if z then Some False else kor w (if f then Some False else c)")
  case None
  show ?thesis unfolding xlf.simps None by simp
next
  case (Some b)
  show ?thesis unfolding xlf.simps Some by simp
qed

lemma xlf_length [simp]: "length (xlf c es) = length es"
proof (induction es arbitrary: c)
  case Nil
  show ?case by simp
next
  case (Cons e es)
  obtain w z f where e: "e = (w, z, f)" by (cases e) auto
  show ?case unfolding e xlf_Cons by (simp add: Cons.IH)
qed

lemma xlf_0:
  assumes "es \<noteq> []"
  shows "xlf c es ! 0 = c"
proof -
  obtain e es' where a: "es = e # es'" using assms by (cases es) auto
  obtain w z f where b: "e = (w, z, f)" by (cases e) auto
  show ?thesis unfolding a b xlf_Cons by simp
qed

lemma xlf_Suc:
  "Suc j < length es \<Longrightarrow> xlf c es ! Suc j
     = (if fst (snd (es ! j)) then Some False
        else kor (fst (es ! j)) (if snd (snd (es ! j)) then Some False else xlf c es ! j))"
proof (induction es arbitrary: c j)
  case Nil
  then show ?case by simp
next
  case (Cons e es)
  obtain w z f where e: "e = (w, z, f)" by (cases e) auto
  define c' where "c' = (if z then Some False else kor w (if f then Some False else c))"
  have x: "xlf c ((w, z, f) # es) = c # xlf c' es" unfolding c'_def by (rule xlf_Cons)
  show ?case unfolding e
  proof (cases j)
    case 0
    then have "es \<noteq> []" using Cons.prems by auto
    then have "xlf c' es ! 0 = c'" by (rule xlf_0)
    then show "xlf c ((w, z, f) # es) ! Suc j
       = (if fst (snd (((w, z, f) # es) ! j)) then Some False
          else kor (fst (((w, z, f) # es) ! j))
                 (if snd (snd (((w, z, f) # es) ! j)) then Some False else xlf c ((w, z, f) # es) ! j))"
      unfolding x 0 by (simp add: c'_def)
  next
    case (Suc i)
    then have i: "Suc i < length es" using Cons.prems by simp
    show "xlf c ((w, z, f) # es) ! Suc j
       = (if fst (snd (((w, z, f) # es) ! j)) then Some False
          else kor (fst (((w, z, f) # es) ! j))
                 (if snd (snd (((w, z, f) # es) ! j)) then Some False else xlf c ((w, z, f) # es) ! j))"
      unfolding x Suc using Cons.IH[OF i, of c'] by simp
  qed
qed

definition xlive :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "xlive z k j \<longleftrightarrow> (\<forall>p. k \<le> p \<and> p < j \<longrightarrow> \<not> z ! p)"

lemma xlive_refl [simp]: "xlive z j j"
  by (auto simp: xlive_def)

lemma xlive_Suc: "k \<le> j \<Longrightarrow> xlive z k (Suc j) \<longleftrightarrow> xlive z k j \<and> \<not> z ! j"
  by (auto simp: xlive_def less_Suc_eq)

lemma xlive_split:
  assumes "k \<le> l" "l \<le> j"
  shows "xlive z k j \<longleftrightarrow> xlive z k l \<and> xlive z l j"
proof -
  have "k \<le> p \<and> p < j \<longleftrightarrow> (k \<le> p \<and> p < l) \<or> (l \<le> p \<and> p < j)" for p using assms by auto
  then show ?thesis unfolding xlive_def by blast
qed

lemma xlive_or:
  "j \<le> length z \<Longrightarrow> j \<le> length cs \<Longrightarrow>
     xlive (map (\<lambda>(z, c). z \<or> c) (zip z cs)) k j \<longleftrightarrow> xlive z k j \<and> xlive cs k j"
  by (auto simp: xlive_def)

definition xnof :: "bool list \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> bool" where
  "xnof fs k j \<longleftrightarrow> (\<forall>p. k < p \<and> p < j \<longrightarrow> \<not> fs ! p)"

lemma xnof_refl [simp]: "xnof fs j (Suc j)"
  by (auto simp: xnof_def)

lemma xnof_Suc: "k < j \<Longrightarrow> xnof fs k (Suc j) \<longleftrightarrow> xnof fs k j \<and> \<not> fs ! j"
  by (auto simp: xnof_def less_Suc_eq)

lemma xex_Suc: "(\<exists>k<Suc j. P k) \<longleftrightarrow> P j \<or> (\<exists>k<j. P k)"
  by (auto simp: less_Suc_eq)

lemma xlf_spec:
  assumes "length w = n" "length z = n" "length fs = n"
  shows "j < n \<Longrightarrow> xkh b (xlf (Some False) (zip w (zip z fs)) ! j) \<longleftrightarrow>
           (\<exists>k<j. xlive z k j \<and> xnof fs k j \<and> xkh b (w ! k))"
proof (induction j)
  case 0
  then have "zip w (zip z fs) \<noteq> []" using assms by auto
  then show ?case by (simp add: xlf_0)
next
  case (Suc j)
  let ?es = "zip w (zip z fs)"
  have l: "length ?es = n" using assms by simp
  have e: "?es ! j = (w ! j, z ! j, fs ! j)" using Suc.prems assms by simp
  have r: "xlf (Some False) ?es ! Suc j
     = (if z ! j then Some False else kor (w ! j) (if fs ! j then Some False else xlf (Some False) ?es ! j))"
    using Suc.prems l by (simp add: xlf_Suc e)
  have ih: "xkh b (xlf (Some False) ?es ! j) \<longleftrightarrow> (\<exists>k<j. xlive z k j \<and> xnof fs k j \<and> xkh b (w ! k))"
    using Suc by simp
  have s: "xlive z k (Suc j) \<and> xnof fs k (Suc j) \<and> xkh b (w ! k)
       \<longleftrightarrow> (xlive z k j \<and> xnof fs k j \<and> xkh b (w ! k)) \<and> \<not> z ! j \<and> \<not> fs ! j" if "k < j" for k
    using that by (auto simp: xlive_Suc xnof_Suc)
  have A: "(\<exists>k<Suc j. xlive z k (Suc j) \<and> xnof fs k (Suc j) \<and> xkh b (w ! k))
      \<longleftrightarrow> (xlive z j (Suc j) \<and> xnof fs j (Suc j) \<and> xkh b (w ! j))
         \<or> (\<exists>k<j. xlive z k (Suc j) \<and> xnof fs k (Suc j) \<and> xkh b (w ! k))"
    by (rule xex_Suc)
  have B: "xlive z j (Suc j) \<and> xnof fs j (Suc j) \<and> xkh b (w ! j) \<longleftrightarrow> \<not> z ! j \<and> xkh b (w ! j)"
    by (simp add: xlive_Suc)
  have C: "(\<exists>k<j. xlive z k (Suc j) \<and> xnof fs k (Suc j) \<and> xkh b (w ! k))
      \<longleftrightarrow> (\<exists>k<j. xlive z k j \<and> xnof fs k j \<and> xkh b (w ! k)) \<and> \<not> z ! j \<and> \<not> fs ! j"
    using s by blast
  show ?case unfolding r A B C using ih by auto
qed

lemma xzip_const: "map (\<lambda>x. (x, c)) z = zip z (map (\<lambda>x. c) z)"
  by (induction z) simp_all

definition xlv :: "bool option list \<Rightarrow> bool list \<Rightarrow> bool option list" where
  "xlv w z = xlf (Some False) (zip w (map (\<lambda>z. (z, False)) z))"

lemma xlv_length [simp]: "length (xlv w z) = min (length w) (length z)"
  by (simp add: xlv_def)

text \<open>\<open>xws b w z j P\<close> is the reading \<open>b\<close> of a value joined over the starts before \<open>j\<close> that
  are not removed for \<open>j\<close>: the weight of the start \<open>k\<close>, and a value whose reading is \<open>P k\<close>.
  The lemmas below split such a value as the definitions of the constructors split the
  membership of a segment; \<open>xws_comp\<close> is the step of the sequence and of the exception, where
  the weights of the second pass are values of the first.\<close>

definition xws :: "bool \<Rightarrow> bool option list \<Rightarrow> bool list \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> bool) \<Rightarrow> bool" where
  "xws b w z j P \<longleftrightarrow> (\<exists>k<j. xlive z k j \<and> xkh b (w ! k) \<and> P k)"

lemma xws_cong: "(\<And>k. k < j \<Longrightarrow> P k = Q k) \<Longrightarrow> xws b w z j P = xws b w z j Q"
  by (auto simp: xws_def)

lemma xws_le: "(\<exists>k\<le>j. xlive z k j \<and> xkh b (w ! k) \<and> P k) \<longleftrightarrow> xws b w z j P \<or> (xkh b (w ! j) \<and> P j)"
  by (auto simp: xws_def order_le_less)

lemma xws_const: "xws b w z j (\<lambda>k. c \<and> P k) \<longleftrightarrow> c \<and> xws b w z j P"
  by (auto simp: xws_def)

lemma xws_False [simp]: "xws b w z j (\<lambda>k. False) = False"
  by (simp add: xws_def)

lemma xws_or: "xws b w z j (\<lambda>k. P k \<or> Q k) \<longleftrightarrow> xws b w z j P \<or> xws b w z j Q"
  by (auto simp: xws_def)

lemma xws_True:
  assumes "length w = n" "length z = n" "j < n"
  shows "xws b w z j (\<lambda>k. True) \<longleftrightarrow> xkh b (xlv w z ! j)"
proof -
  have "xnof (map (\<lambda>x. False) z) k j" for k using assms by (simp add: xnof_def)
  moreover have "xkh b (xlf (Some False) (zip w (zip z (map (\<lambda>x. False) z))) ! j)
      \<longleftrightarrow> (\<exists>k<j. xlive z k j \<and> xnof (map (\<lambda>x. False) z) k j \<and> xkh b (w ! k))"
    using assms by (intro xlf_spec) simp_all
  ultimately show ?thesis by (simp add: xws_def xlv_def xzip_const)
qed

lemma xws_nof:
  assumes "length w = n" "length z = n" "length fs = n" "j < n"
  shows "xws b w z j (\<lambda>k. xnof fs k j) \<longleftrightarrow> xkh b (xlf (Some False) (zip w (zip z fs)) ! j)"
  unfolding xlf_spec[OF assms] xws_def by blast

lemma xws_split:
  "xws b w z j (\<lambda>k. A k \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> B k l)) \<longleftrightarrow>
     xws b w z j A \<or> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> B k l) \<or> xws b w z j (\<lambda>k. B k j)"
proof -
  have "(\<exists>l. k \<le> l \<and> l \<le> j \<and> B k l) \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l < j \<and> B k l) \<or> B k j" if "k < j" for k
    using that by (auto simp: order_le_less)
  then show ?thesis unfolding xws_def by blast
qed

lemma xws_comp:
  assumes "\<And>l. l < j \<Longrightarrow> xkh b (v ! l) \<longleftrightarrow> (\<exists>k\<le>l. xlive z k l \<and> xkh b (w ! k) \<and> F k l)"
  shows "xws b v z j G \<longleftrightarrow> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> F k l \<and> G l)"
proof
  assume "xws b v z j G"
  then obtain l where l: "l < j" "xlive z l j" "xkh b (v ! l)" "G l" by (auto simp: xws_def)
  from assms[OF l(1)] l(3) obtain k where k: "k \<le> l" "xlive z k l" "xkh b (w ! k)" "F k l" by blast
  have "xlive z k j" using xlive_split[of k l j z] k l by simp
  moreover have "k < j" using k l by simp
  ultimately show "xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> F k l \<and> G l)"
    unfolding xws_def using k l by blast
next
  assume "xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> F k l \<and> G l)"
  then obtain k l where k: "k < j" "xlive z k j" "xkh b (w ! k)" "k \<le> l" "l < j" "F k l" "G l"
    unfolding xws_def by blast
  have x: "xlive z k l \<and> xlive z l j" using xlive_split[of k l j z] k by simp
  then have "xkh b (v ! l)" using assms[OF k(5)] k by blast
  then show "xws b v z j G" unfolding xws_def using x k by blast
qed

lemma xws_mask:
  assumes "length w = n" "length cs = n" "j \<le> n"
  shows "xws b (map (\<lambda>(w, c). if c then w else Some False) (zip w cs)) z j P \<longleftrightarrow> xws b w z j (\<lambda>k. cs ! k \<and> P k)"
    and "xws b (map (\<lambda>(w, c). if c then Some False else w) (zip w cs)) z j P \<longleftrightarrow> xws b w z j (\<lambda>k. \<not> cs ! k \<and> P k)"
  using assms by (auto simp: xws_def split: if_splits)

text \<open>The pass. \<open>xtm t \<pi> w z\<close> gives for every entry \<open>j\<close> of \<open>\<pi>\<close>: the table, over the
  outcomes and the modes, of the membership in \<open>t\<close> of the segments from a start before \<open>j\<close> to
  \<open>j\<close>, joined over the starts with their weights (\<open>xS\<close>); the table of the membership of the
  segment of the one entry \<open>j\<close> (\<open>xI\<close>); and in the same way the two values of the extension
  \<open>ext3\<close>, for the segments from a start before \<open>j\<close> (\<open>xX\<close>) and for the one entry (\<open>xY\<close>). The
  segment of one entry is kept apart, without a weight: the constructor above joins it with the
  weight of the entry, which for the second part of a sequence comes from the first part at the
  same entry. An atom reads its entry and the scan of the weights. A choice runs both parts
  with the same weights and marks and joins their values (\<open>xorc\<close>). A sequence runs its first
  part, then its second part with, as the weight of an entry, the value that the first part
  gives for the outcome \<open>Done\<close> on the segments that end there (\<open>xdone\<close>), and joins the two as
  the definition does (\<open>xthenc\<close>). An exception runs its body with one more mark at every entry where its condition
  holds, so that a segment counts only up to the first such entry, then its handler with, as
  the weight of such an entry, the value of the extension of the body on the segments that end
  there (\<open>xunlc\<close>). A conditional runs each branch with the weights of the starts at which the
  condition chooses it (\<open>xifc\<close>). A conjunction is unknown wherever a segment counts, as in the
  definitions. Every part of the term has one pass.\<close>

definition xdone where
  "xdone p w = kor (xany (xget (xS p) Done)) (kand w (xany (xget (xI p) Done)))"

definition xorc where
  "xorc p q = (xmk (\<lambda>r m. kor (xget (xS p) r m) (xget (xS q) r m)),
               xmk (\<lambda>r m. kor (xget (xI p) r m) (xget (xI q) r m)),
               kor (xX p) (xX q), kor (xY p) (xY q))"

definition xthenc where
  "xthenc p q =
     (xmk (\<lambda>r m. kor (xget (xS q) r m)
                    (kor (xmm (xget (xS p) Done) (xget (xI q) r) m)
                         (if r = Done then Some False else xget (xS p) r m))),
      xmk (\<lambda>r m. kor (xmm (xget (xI p) Done) (xget (xI q) r) m)
                    (if r = Done then Some False else xget (xI p) r m)),
      kor (xX p) (kor (xX q) (kand (xany (xget (xS p) Done)) (xY q))),
      kor (xY p) (kand (xany (xget (xI p) Done)) (xY q)))"

definition xunlc where
  "xunlc p q c l =
     (xmk (\<lambda>r m. kor (xget (xS p) r m)
                    (kor (xkap (\<lambda>r'. xget (xS q) r' m) r)
                         (if c then kand (xX p) (xkap (\<lambda>r'. xget (xI q) r' m) r) else Some False))),
      xmk (\<lambda>r m. kor (xget (xI p) r m)
                    (if c then kand (xY p) (xkap (\<lambda>r'. xget (xI q) r' m) r) else Some False)),
      kand l None, None)"

definition xifc where
  "xifc p q c = (xmk (\<lambda>r m. kor (xget (xS p) r m) (xget (xS q) r m)), (if c then xI p else xI q),
                 kor (xX p) (xX q), (if c then xY p else xY q))"

fun xtm :: "('n, 'v :: value_order, 's, 'a) tm \<Rightarrow> ('n, 'v, 't, 's, 'a) trace \<Rightarrow> bool option list \<Rightarrow> bool list
    \<Rightarrow> (((bool option \<times> bool option \<times> bool option) \<times> (bool option \<times> bool option \<times> bool option)
          \<times> (bool option \<times> bool option \<times> bool option))
        \<times> ((bool option \<times> bool option \<times> bool option) \<times> (bool option \<times> bool option \<times> bool option)
          \<times> (bool option \<times> bool option \<times> bool option))
        \<times> bool option \<times> bool option) list" where
  "xtm (TMust s a) \<pi> w z =
     map (\<lambda>(e, l). (xmk (\<lambda>r m. if r = Done \<and> m = Exec \<and> does s a (evt e) then l else Some False),
                    xmk (\<lambda>r m. Some False), l, Some True))
         (zip \<pi> (xlv w z))"
| "xtm (TMay s a c) \<pi> w z =
     (let cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi> in
      map (\<lambda>(e, cp, cj, l).
             (xmk (\<lambda>r m. if r = Done \<and> m = Exec \<and> does s a (evt e) \<and> cp then l else Some False),
              xmk (\<lambda>r m. Some (r = Done \<and> m = Inst)),
              kand l (if cj then Some True else None), if cj then Some True else None))
          (zip \<pi> (zip (False # cs) (zip cs (xlv w z)))))"
| "xtm (TMustNot s a c) \<pi> w z =
     (let cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>;
          fs = map (\<lambda>(e, cp). does s a (evt e) \<and> cp) (zip \<pi> (False # cs)) in
      map (\<lambda>(f, cj, l).
             (xmk (\<lambda>r m. if r = Violated \<and> m = Exec \<and> f then l else Some False),
              xmk (\<lambda>r m. Some (r = Done \<and> m = Held)),
              kand (if f then Some False else l) (if cj then Some True else None),
              if cj then Some True else None))
          (zip fs (zip cs (xlf (Some False) (zip w (zip z fs))))))"
| "xtm (TOr t u) \<pi> w z = map (\<lambda>(p, q). xorc p q) (zip (xtm t \<pi> w z) (xtm u \<pi> w z))"
| "xtm (TThen t u) \<pi> w z =
     (let ps = xtm t \<pi> w z;
          qs = xtm u \<pi> (map (\<lambda>(p, w). xdone p w) (zip ps w)) z in
      map (\<lambda>(p, q). xthenc p q) (zip ps qs))"
| "xtm (TUnless t c u) \<pi> w z =
     (let cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>;
          ps = xtm t \<pi> w (map (\<lambda>(z, c). z \<or> c) (zip z cs));
          qs = xtm u \<pi> (map (\<lambda>(p, w, c). if c then kor (xX p) (kand w (xY p)) else Some False)
                             (zip ps (zip w cs))) z in
      map (\<lambda>(p, q, c, l). xunlc p q c l) (zip ps (zip qs (zip cs (xlv w z)))))"
| "xtm (TAnd t u) \<pi> w z =
     map (\<lambda>l. (xmk (\<lambda>r m. kand l None), xmk (\<lambda>r m. None), kand l None, None)) (xlv w z)"
| "xtm (TIf c t u) \<pi> w z =
     (let cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>;
          ps = xtm t \<pi> (map (\<lambda>(w, c). if c then w else Some False) (zip w cs)) z;
          qs = xtm u \<pi> (map (\<lambda>(w, c). if c then Some False else w) (zip w cs)) z in
      map (\<lambda>(p, q, c). xifc p q c) (zip ps (zip qs cs)))"
| "xtm TSkip \<pi> w z =
     map (\<lambda>e. (xmk (\<lambda>r m. Some False), xmk (\<lambda>r m. Some (r = Done \<and> m = Inst)), Some False, Some False)) \<pi>"

lemma xthenc_S: "xkh b (xget (xS (xthenc p q)) r m) \<longleftrightarrow>
     xkh b (xget (xS q) r m)
   \<or> (\<exists>m1 m2. mmax m1 m2 = m \<and> xkh b (xget (xS p) Done m1) \<and> xkh b (xget (xI q) r m2))
   \<or> (r \<noteq> Done \<and> xkh b (xget (xS p) r m))"
  by (auto simp: xthenc_def)

lemma xthenc_I: "xkh b (xget (xI (xthenc p q)) r m) \<longleftrightarrow>
     (\<exists>m1 m2. mmax m1 m2 = m \<and> xkh b (xget (xI p) Done m1) \<and> xkh b (xget (xI q) r m2))
   \<or> (r \<noteq> Done \<and> xkh b (xget (xI p) r m))"
  by (auto simp: xthenc_def)

lemma xthenc_X: "xkh b (xX (xthenc p q)) \<longleftrightarrow>
     xkh b (xX p) \<or> xkh b (xX q) \<or> ((\<exists>m. xkh b (xget (xS p) Done m)) \<and> xkh b (xY q))"
  by (simp add: xthenc_def)

lemma xthenc_Y: "xkh b (xY (xthenc p q)) \<longleftrightarrow>
     xkh b (xY p) \<or> ((\<exists>m. xkh b (xget (xI p) Done m)) \<and> xkh b (xY q))"
  by (simp add: xthenc_def)

lemma xunlc_S: "xkh b (xget (xS (xunlc p q c l)) r m) \<longleftrightarrow>
     xkh b (xget (xS p) r m)
   \<or> (\<exists>r'. kappa r' = r \<and> xkh b (xget (xS q) r' m))
   \<or> (c \<and> xkh b (xX p) \<and> (\<exists>r'. kappa r' = r \<and> xkh b (xget (xI q) r' m)))"
  by (auto simp: xunlc_def)

lemma xunlc_I: "xkh b (xget (xI (xunlc p q c l)) r m) \<longleftrightarrow>
     xkh b (xget (xI p) r m)
   \<or> (c \<and> xkh b (xY p) \<and> (\<exists>r'. kappa r' = r \<and> xkh b (xget (xI q) r' m)))"
  by (auto simp: xunlc_def)

text \<open>What a pass returns: \<open>xok t \<pi> w z ps\<close> says that \<open>ps\<close> has, at every entry, the four
  values of \<open>t\<close> on \<open>\<pi>\<close> with the weights \<open>w\<close> and the marks \<open>z\<close>.\<close>

definition xok where
  "xok t \<pi> w z ps \<longleftrightarrow> length ps = length \<pi> \<and> (\<forall>j<length \<pi>.
       (\<forall>b r m. xkh b (xget (xS (ps ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m t (xcut \<pi> k j) r m)))
     \<and> (\<forall>r m. xget (xI (ps ! j)) r m = mem3m t [\<pi> ! j] r m)
     \<and> (\<forall>b. xkh b (xX (ps ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 t (xcut \<pi> k j))))
     \<and> xY (ps ! j) = ext3 t [\<pi> ! j])"

lemma xokI:
  assumes "length ps = length \<pi>"
    and "\<And>j b r m. j < length \<pi> \<Longrightarrow>
           xkh b (xget (xS (ps ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m t (xcut \<pi> k j) r m))"
    and "\<And>j r m. j < length \<pi> \<Longrightarrow> xget (xI (ps ! j)) r m = mem3m t [\<pi> ! j] r m"
    and "\<And>j b. j < length \<pi> \<Longrightarrow> xkh b (xX (ps ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 t (xcut \<pi> k j)))"
    and "\<And>j. j < length \<pi> \<Longrightarrow> xY (ps ! j) = ext3 t [\<pi> ! j]"
  shows "xok t \<pi> w z ps"
  using assms by (simp add: xok_def)

lemma xokD:
  assumes "xok t \<pi> w z ps"
  shows "length ps = length \<pi>"
    and "j < length \<pi> \<Longrightarrow> xkh b (xget (xS (ps ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m t (xcut \<pi> k j) r m))"
    and "j < length \<pi> \<Longrightarrow> xget (xI (ps ! j)) r m = mem3m t [\<pi> ! j] r m"
    and "j < length \<pi> \<Longrightarrow> xkh b (xX (ps ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 t (xcut \<pi> k j)))"
    and "j < length \<pi> \<Longrightarrow> xY (ps ! j) = ext3 t [\<pi> ! j]"
  using assms by (simp_all add: xok_def)

text \<open>The sequence and the exception on a trace of one entry, and the exception on a segment
  with the entries where its condition holds given as a list.\<close>

lemma xone_then:
  "xkh b (mem3m (TThen t u) [e] r m) \<longleftrightarrow>
     (\<exists>m1 m2. mmax m1 m2 = m \<and> xkh b (mem3m t [e] Done m1) \<and> xkh b (mem3m u [e] r m2))
     \<or> (r \<noteq> Done \<and> xkh b (mem3m t [e] r m))"
  unfolding xkh_mem3m_then by simp

lemma xone_then_ext:
  "xkh b (ext3 (TThen t u) [e]) \<longleftrightarrow> xkh b (ext3 t [e]) \<or> (xkh b (mem3 t [e] Done) \<and> xkh b (ext3 u [e]))"
  unfolding xkh_ext3_then by simp

lemma xone_unless:
  "xkh b (mem3m (TUnless t c u) [e] r m) \<longleftrightarrow>
     xkh b (mem3m t [e] r m)
     \<or> (eval c (sta e) = Some True \<and> xkh b (ext3 t [e])
          \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u [e] r' m)))"
  unfolding xkh_mem3m_unless by (simp add: first_at_def st_def)

lemma xcut_unless_cs:
  assumes "k \<le> j" "j < length \<pi>" and cs: "cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>"
  shows "xkh b (mem3m (TUnless t c u) (xcut \<pi> k j) r m) \<longleftrightarrow>
     (xkh b (mem3m t (xcut \<pi> k j) r m) \<and> xlive cs k j)
     \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> (cs ! l \<and> xlive cs k l \<and> xkh b (ext3 t (xcut \<pi> k l)))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> l j) r' m)))"
proof -
  have C: "eval c (st \<pi> l) = Some True \<longleftrightarrow> cs ! l" if "l \<le> j" for l
    using that assms by (simp add: st_def)
  have N: "(\<forall>p. k \<le> p \<and> p < l \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True) \<longleftrightarrow> xlive cs k l" if "l \<le> j" for l
    using that assms by (auto simp: xlive_def st_def)
  have X: "(\<exists>l. k \<le> l \<and> l \<le> j \<and> eval c (st \<pi> l) = Some True
            \<and> (\<forall>p. k \<le> p \<and> p < l \<longrightarrow> eval c (st \<pi> p) \<noteq> Some True)
            \<and> xkh b (ext3 t (xcut \<pi> k l))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> l j) r' m)))
      \<longleftrightarrow> (\<exists>l. k \<le> l \<and> l \<le> j \<and> (cs ! l \<and> xlive cs k l \<and> xkh b (ext3 t (xcut \<pi> k l)))
            \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> l j) r' m)))"
    using C N by blast
  show ?thesis unfolding xcut_unless[OF assms(1,2)] N[OF order_refl] X ..
qed

text \<open>The pass is right for every constructor, on a trace in time order and with one weight
  and one mark for every entry; so it is right for every term (\<open>xtm_ok\<close>).\<close>

lemma xok_skip:
  "xok TSkip \<pi> w z
     (map (\<lambda>e. (xmk (\<lambda>r m. Some False), xmk (\<lambda>r m. Some (r = Done \<and> m = Inst)), Some False, Some False)) \<pi>)"
    (is "xok _ _ _ _ ?rs")
proof (rule xokI)
  show "length ?rs = length \<pi>" by simp
next
  fix j b r m assume j: "j < length \<pi>"
  have "xws b w z j (\<lambda>k. xkh b (mem3m TSkip (xcut \<pi> k j) r m)) = xws b w z j (\<lambda>k. False)"
    using j by (intro xws_cong) (simp add: xcut_length)
  then show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m TSkip (xcut \<pi> k j) r m))"
    using j by simp
next
  fix j r m assume j: "j < length \<pi>"
  show "xget (xI (?rs ! j)) r m = mem3m TSkip [\<pi> ! j] r m" using j by auto
next
  fix j b assume j: "j < length \<pi>"
  show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 TSkip (xcut \<pi> k j)))" using j by simp
next
  fix j assume j: "j < length \<pi>"
  show "xY (?rs ! j) = ext3 TSkip [\<pi> ! j]" using j by simp
qed

lemma xok_and:
  assumes lw: "length w = length \<pi>" and lz: "length z = length \<pi>"
  shows "xok (TAnd t u) \<pi> w z
     (map (\<lambda>l. (xmk (\<lambda>r m. kand l None), xmk (\<lambda>r m. None), kand l None, None)) (xlv w z))"
    (is "xok _ _ _ _ ?rs")
proof (rule xokI)
  show "length ?rs = length \<pi>" using lw lz by simp
next
  fix j b r m assume j: "j < length \<pi>"
  have "xws b w z j (\<lambda>k. xkh b (mem3m (TAnd t u) (xcut \<pi> k j) r m)) = xws b w z j (\<lambda>k. \<not> b \<and> True)"
    by simp
  then have R: "xws b w z j (\<lambda>k. xkh b (mem3m (TAnd t u) (xcut \<pi> k j) r m)) \<longleftrightarrow> \<not> b \<and> xkh b (xlv w z ! j)"
    unfolding xws_const xws_True[OF lw lz j] .
  show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TAnd t u) (xcut \<pi> k j) r m))"
    unfolding R using j lw lz by auto
next
  fix j r m assume j: "j < length \<pi>"
  show "xget (xI (?rs ! j)) r m = mem3m (TAnd t u) [\<pi> ! j] r m" using j lw lz by simp
next
  fix j b assume j: "j < length \<pi>"
  have "xws b w z j (\<lambda>k. xkh b (ext3 (TAnd t u) (xcut \<pi> k j))) = xws b w z j (\<lambda>k. \<not> b \<and> True)"
    by simp
  then have R: "xws b w z j (\<lambda>k. xkh b (ext3 (TAnd t u) (xcut \<pi> k j))) \<longleftrightarrow> \<not> b \<and> xkh b (xlv w z ! j)"
    unfolding xws_const xws_True[OF lw lz j] .
  show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TAnd t u) (xcut \<pi> k j)))"
    unfolding R using j lw lz by auto
next
  fix j assume j: "j < length \<pi>"
  show "xY (?rs ! j) = ext3 (TAnd t u) [\<pi> ! j]" using j lw lz by simp
qed

lemma xok_must:
  assumes so: "sorted (map tstamp \<pi>)" and lw: "length w = length \<pi>" and lz: "length z = length \<pi>"
  shows "xok (TMust s a) \<pi> w z
     (map (\<lambda>(e, l). (xmk (\<lambda>r m. if r = Done \<and> m = Exec \<and> does s a (evt e) then l else Some False),
                    xmk (\<lambda>r m. Some False), l, Some True))
          (zip \<pi> (xlv w z)))" (is "xok _ _ _ _ ?rs")
proof -
  have rj: "?rs ! j = (xmk (\<lambda>r m. if r = Done \<and> m = Exec \<and> does s a (evt (\<pi> ! j)) then xlv w z ! j else Some False),
        xmk (\<lambda>r m. Some False), xlv w z ! j, Some True)" if "j < length \<pi>" for j
    using that lw lz by simp
  show ?thesis
  proof (rule xokI)
    show "length ?rs = length \<pi>" using lw lz by simp
  next
    fix j b r m assume j: "j < length \<pi>"
    have "xws b w z j (\<lambda>k. xkh b (mem3m (TMust s a) (xcut \<pi> k j) r m))
        = xws b w z j (\<lambda>k. (does s a (evt (\<pi> ! j)) \<and> r = Done \<and> m = Exec) \<and> True)"
      using so j by (intro xws_cong) (simp del: mem3m.simps add: xcut_must)
    then have R: "xws b w z j (\<lambda>k. xkh b (mem3m (TMust s a) (xcut \<pi> k j) r m))
        \<longleftrightarrow> (does s a (evt (\<pi> ! j)) \<and> r = Done \<and> m = Exec) \<and> xkh b (xlv w z ! j)"
      unfolding xws_const xws_True[OF lw lz j] .
    show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TMust s a) (xcut \<pi> k j) r m))"
      unfolding R rj[OF j] by auto
  next
    fix j r m assume j: "j < length \<pi>"
    show "xget (xI (?rs ! j)) r m = mem3m (TMust s a) [\<pi> ! j] r m"
      unfolding rj[OF j] by auto
  next
    fix j b assume j: "j < length \<pi>"
    have "xws b w z j (\<lambda>k. xkh b (ext3 (TMust s a) (xcut \<pi> k j))) = xws b w z j (\<lambda>k. True)"
      using so j by (intro xws_cong) (simp del: ext3.simps add: xcut_must)
    then have R: "xws b w z j (\<lambda>k. xkh b (ext3 (TMust s a) (xcut \<pi> k j))) \<longleftrightarrow> xkh b (xlv w z ! j)"
      unfolding xws_True[OF lw lz j] .
    show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TMust s a) (xcut \<pi> k j)))"
      unfolding R rj[OF j] by simp
  next
    fix j assume j: "j < length \<pi>"
    show "xY (?rs ! j) = ext3 (TMust s a) [\<pi> ! j]"
      unfolding rj[OF j] by (simp add: is_trace_def)
  qed
qed

lemma xok_may:
  assumes so: "sorted (map tstamp \<pi>)" and lw: "length w = length \<pi>" and lz: "length z = length \<pi>"
    and cs: "cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>"
  shows "xok (TMay s a c) \<pi> w z
     (map (\<lambda>(e, cp, cj, l).
             (xmk (\<lambda>r m. if r = Done \<and> m = Exec \<and> does s a (evt e) \<and> cp then l else Some False),
              xmk (\<lambda>r m. Some (r = Done \<and> m = Inst)),
              kand l (if cj then Some True else None), if cj then Some True else None))
          (zip \<pi> (zip (False # cs) (zip cs (xlv w z)))))" (is "xok _ _ _ _ ?rs")
proof -
  have lc: "length cs = length \<pi>" using cs by simp
  have cj: "cs ! j \<longleftrightarrow> eval c (st \<pi> j) = Some True" if "j < length \<pi>" for j
    using that cs by (simp add: st_def)
  have cp: "(False # cs) ! j \<longleftrightarrow> 0 < j \<and> eval c (st \<pi> (j - 1)) = Some True" if "j < length \<pi>" for j
    using that cj[of "j - 1"] by (cases j) simp_all
  have rj: "?rs ! j = (xmk (\<lambda>r m. if r = Done \<and> m = Exec \<and> does s a (evt (\<pi> ! j)) \<and> (False # cs) ! j
                                   then xlv w z ! j else Some False),
        xmk (\<lambda>r m. Some (r = Done \<and> m = Inst)),
        kand (xlv w z ! j) (if cs ! j then Some True else None), if cs ! j then Some True else None)"
    if "j < length \<pi>" for j using that lw lz lc by simp
  show ?thesis
  proof (rule xokI)
    show "length ?rs = length \<pi>" using lw lz lc by simp
  next
    fix j b r m assume j: "j < length \<pi>"
    have "xws b w z j (\<lambda>k. xkh b (mem3m (TMay s a c) (xcut \<pi> k j) r m))
        = xws b w z j (\<lambda>k. (r = Done \<and> m = Exec \<and> does s a (evt (\<pi> ! j))
                              \<and> eval c (st \<pi> (j - 1)) = Some True) \<and> True)"
      using so j by (intro xws_cong) (simp del: mem3m.simps add: xcut_may)
    then have R: "xws b w z j (\<lambda>k. xkh b (mem3m (TMay s a c) (xcut \<pi> k j) r m))
        \<longleftrightarrow> (r = Done \<and> m = Exec \<and> does s a (evt (\<pi> ! j)) \<and> eval c (st \<pi> (j - 1)) = Some True)
            \<and> xkh b (xlv w z ! j)"
      unfolding xws_const xws_True[OF lw lz j] .
    have p: "0 < j" if "xkh b (xlv w z ! j)"
      using that unfolding xws_True[OF lw lz j, symmetric] by (auto simp: xws_def)
    show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TMay s a c) (xcut \<pi> k j) r m))"
      unfolding R rj[OF j] using p by (auto simp: cp[OF j])
  next
    fix j r m assume j: "j < length \<pi>"
    show "xget (xI (?rs ! j)) r m = mem3m (TMay s a c) [\<pi> ! j] r m"
      unfolding rj[OF j] by auto
  next
    fix j b assume j: "j < length \<pi>"
    have "xws b w z j (\<lambda>k. xkh b (ext3 (TMay s a c) (xcut \<pi> k j)))
        = xws b w z j (\<lambda>k. xkh b (if cs ! j then Some True else None) \<and> True)"
      using so j by (intro xws_cong) (simp del: ext3.simps add: xcut_may cj)
    then have R: "xws b w z j (\<lambda>k. xkh b (ext3 (TMay s a c) (xcut \<pi> k j)))
        \<longleftrightarrow> xkh b (if cs ! j then Some True else None) \<and> xkh b (xlv w z ! j)"
      unfolding xws_const xws_True[OF lw lz j] .
    show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TMay s a c) (xcut \<pi> k j)))"
      unfolding R rj[OF j] by auto
  next
    fix j assume j: "j < length \<pi>"
    show "xY (?rs ! j) = ext3 (TMay s a c) [\<pi> ! j]"
      unfolding rj[OF j] using j cs by (simp add: is_trace_def st_def)
  qed
qed

lemma xok_mustnot:
  assumes so: "sorted (map tstamp \<pi>)" and lw: "length w = length \<pi>" and lz: "length z = length \<pi>"
    and cs: "cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>"
    and fs: "fs = map (\<lambda>(e, cp). does s a (evt e) \<and> cp) (zip \<pi> (False # cs))"
  shows "xok (TMustNot s a c) \<pi> w z
     (map (\<lambda>(f, cj, l).
             (xmk (\<lambda>r m. if r = Violated \<and> m = Exec \<and> f then l else Some False),
              xmk (\<lambda>r m. Some (r = Done \<and> m = Held)),
              kand (if f then Some False else l) (if cj then Some True else None),
              if cj then Some True else None))
          (zip fs (zip cs (xlf (Some False) (zip w (zip z fs))))))" (is "xok _ _ _ _ ?rs")
proof -
  let ?l = "xlf (Some False) (zip w (zip z fs))"
  have lc: "length cs = length \<pi>" using cs by simp
  have lf: "length fs = length \<pi>" using fs lc by simp
  have cj: "cs ! j \<longleftrightarrow> eval c (st \<pi> j) = Some True" if "j < length \<pi>" for j
    using that cs by (simp add: st_def)
  have fj: "fs ! j \<longleftrightarrow> forbidden s a c \<pi> j" if "j < length \<pi>" for j
  proof (cases j)
    case 0
    then show ?thesis using that fs lc by (simp add: forbidden_def)
  next
    case (Suc i)
    then show ?thesis using that fs lc cj[of i] by (simp add: forbidden_def)
  qed
  have nf: "xnof fs k j \<longleftrightarrow> (\<forall>p. k < p \<and> p < j \<longrightarrow> \<not> forbidden s a c \<pi> p)" if "j < length \<pi>" for k j
    using that by (auto simp: xnof_def fj)
  have rj: "?rs ! j = (xmk (\<lambda>r m. if r = Violated \<and> m = Exec \<and> fs ! j then ?l ! j else Some False),
        xmk (\<lambda>r m. Some (r = Done \<and> m = Held)),
        kand (if fs ! j then Some False else ?l ! j) (if cs ! j then Some True else None),
        if cs ! j then Some True else None)" if "j < length \<pi>" for j
    using that lw lz lc lf by simp
  have L: "xws b w z j (\<lambda>k. xnof fs k j) \<longleftrightarrow> xkh b (?l ! j)" if "j < length \<pi>" for j b
    using that by (rule xws_nof[OF lw lz lf])
  show ?thesis
  proof (rule xokI)
    show "length ?rs = length \<pi>" using lw lz lc lf by simp
  next
    fix j b r m assume j: "j < length \<pi>"
    have "xws b w z j (\<lambda>k. xkh b (mem3m (TMustNot s a c) (xcut \<pi> k j) r m))
        = xws b w z j (\<lambda>k. (r = Violated \<and> m = Exec \<and> fs ! j) \<and> xnof fs k j)"
      using so j by (intro xws_cong) (auto simp del: mem3m.simps simp add: xcut_mustnot fj nf)
    then have R: "xws b w z j (\<lambda>k. xkh b (mem3m (TMustNot s a c) (xcut \<pi> k j) r m))
        \<longleftrightarrow> (r = Violated \<and> m = Exec \<and> fs ! j) \<and> xkh b (?l ! j)"
      unfolding xws_const L[OF j] .
    show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TMustNot s a c) (xcut \<pi> k j) r m))"
      unfolding R rj[OF j] by auto
  next
    fix j r m assume j: "j < length \<pi>"
    show "xget (xI (?rs ! j)) r m = mem3m (TMustNot s a c) [\<pi> ! j] r m"
      unfolding rj[OF j] by (auto simp: forbidden_def)
  next
    fix j b assume j: "j < length \<pi>"
    have "xws b w z j (\<lambda>k. xkh b (ext3 (TMustNot s a c) (xcut \<pi> k j)))
        = xws b w z j (\<lambda>k. (\<not> fs ! j \<and> xkh b (if cs ! j then Some True else None)) \<and> xnof fs k j)"
    proof (rule xws_cong)
      fix k assume k: "k < j"
      have e: "(\<exists>p. k < p \<and> p \<le> j \<and> forbidden s a c \<pi> p) \<longleftrightarrow> \<not> xnof fs k j \<or> fs ! j"
        unfolding nf[OF j] fj[OF j] using k by (auto simp: order_le_less)
      have "ext3 (TMustNot s a c) (xcut \<pi> k j)
          = (if \<not> xnof fs k j \<or> fs ! j then Some False
             else if cs ! j then Some True else None)"
        using so j k xcut_mustnot(2)[of \<pi> k j s a c] by (simp del: ext3.simps add: e cj)
      then show "xkh b (ext3 (TMustNot s a c) (xcut \<pi> k j))
          = ((\<not> fs ! j \<and> xkh b (if cs ! j then Some True else None)) \<and> xnof fs k j)"
        by auto
    qed
    then have R: "xws b w z j (\<lambda>k. xkh b (ext3 (TMustNot s a c) (xcut \<pi> k j)))
        \<longleftrightarrow> (\<not> fs ! j \<and> xkh b (if cs ! j then Some True else None)) \<and> xkh b (?l ! j)"
      unfolding xws_const L[OF j] .
    show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TMustNot s a c) (xcut \<pi> k j)))"
      unfolding R rj[OF j] by auto
  next
    fix j assume j: "j < length \<pi>"
    show "xY (?rs ! j) = ext3 (TMustNot s a c) [\<pi> ! j]"
      unfolding rj[OF j] using j cs by (simp add: is_trace_def st_def forbidden_def)
  qed
qed

lemma xok_or:
  assumes p: "xok t \<pi> w z ps" and q: "xok u \<pi> w z qs"
  shows "xok (TOr t u) \<pi> w z (map (\<lambda>(p, q). xorc p q) (zip ps qs))" (is "xok _ _ _ _ ?rs")
proof -
  have lp: "length ps = length \<pi>" using p by (rule xokD(1))
  have lq: "length qs = length \<pi>" using q by (rule xokD(1))
  have rj: "?rs ! j = xorc (ps ! j) (qs ! j)" if "j < length \<pi>" for j using that lp lq by simp
  show ?thesis
  proof (rule xokI)
    show "length ?rs = length \<pi>" using lp lq by simp
  next
    fix j b r m assume j: "j < length \<pi>"
    show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TOr t u) (xcut \<pi> k j) r m))"
      unfolding rj[OF j] by (simp add: xorc_def xokD(2)[OF p j] xokD(2)[OF q j] xws_or)
  next
    fix j r m assume j: "j < length \<pi>"
    show "xget (xI (?rs ! j)) r m = mem3m (TOr t u) [\<pi> ! j] r m"
      unfolding rj[OF j] by (simp add: xorc_def xokD(3)[OF p j] xokD(3)[OF q j])
  next
    fix j b assume j: "j < length \<pi>"
    show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TOr t u) (xcut \<pi> k j)))"
      unfolding rj[OF j] by (simp add: xorc_def xokD(4)[OF p j] xokD(4)[OF q j] xws_or)
  next
    fix j assume j: "j < length \<pi>"
    show "xY (?rs ! j) = ext3 (TOr t u) [\<pi> ! j]"
      unfolding rj[OF j] by (simp add: xorc_def xokD(5)[OF p j] xokD(5)[OF q j])
  qed
qed

lemma xok_if:
  assumes lw: "length w = length \<pi>"
    and cs: "cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>"
    and p: "xok t \<pi> (map (\<lambda>(w, c). if c then w else Some False) (zip w cs)) z ps"
    and q: "xok u \<pi> (map (\<lambda>(w, c). if c then Some False else w) (zip w cs)) z qs"
  shows "xok (TIf c t u) \<pi> w z (map (\<lambda>(p, q, c). xifc p q c) (zip ps (zip qs cs)))" (is "xok _ _ _ _ ?rs")
proof -
  have lc: "length cs = length \<pi>" using cs by simp
  have lp: "length ps = length \<pi>" using p by (rule xokD(1))
  have lq: "length qs = length \<pi>" using q by (rule xokD(1))
  have ck: "cs ! k \<longleftrightarrow> eval c (st \<pi> k) = Some True" if "k < length \<pi>" for k
    using that cs by (simp add: st_def)
  have rj: "?rs ! j = xifc (ps ! j) (qs ! j) (cs ! j)" if "j < length \<pi>" for j
    using that lp lq lc by simp
  note M = xws_mask[OF lw lc]
  show ?thesis
  proof (rule xokI)
    show "length ?rs = length \<pi>" using lp lq lc by simp
  next
    fix j b r m assume j: "j < length \<pi>"
    have jl: "j \<le> length \<pi>" using j by simp
    have "xws b w z j (\<lambda>k. xkh b (mem3m (TIf c t u) (xcut \<pi> k j) r m))
        = xws b w z j (\<lambda>k. (cs ! k \<and> xkh b (mem3m t (xcut \<pi> k j) r m))
                            \<or> (\<not> cs ! k \<and> xkh b (mem3m u (xcut \<pi> k j) r m)))"
      using j by (intro xws_cong) (auto simp del: mem3m.simps simp add: xcut_if ck)
    then have R: "xws b w z j (\<lambda>k. xkh b (mem3m (TIf c t u) (xcut \<pi> k j) r m))
        \<longleftrightarrow> xws b w z j (\<lambda>k. cs ! k \<and> xkh b (mem3m t (xcut \<pi> k j) r m))
            \<or> xws b w z j (\<lambda>k. \<not> cs ! k \<and> xkh b (mem3m u (xcut \<pi> k j) r m))"
      unfolding xws_or .
    show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TIf c t u) (xcut \<pi> k j) r m))"
      unfolding R rj[OF j] by (simp add: xifc_def xokD(2)[OF p j] xokD(2)[OF q j] M[OF jl])
  next
    fix j r m assume j: "j < length \<pi>"
    show "xget (xI (?rs ! j)) r m = mem3m (TIf c t u) [\<pi> ! j] r m"
      unfolding rj[OF j] using j cs by (auto simp: xifc_def xokD(3)[OF p j] xokD(3)[OF q j] st_def)
  next
    fix j b assume j: "j < length \<pi>"
    have jl: "j \<le> length \<pi>" using j by simp
    have "xws b w z j (\<lambda>k. xkh b (ext3 (TIf c t u) (xcut \<pi> k j)))
        = xws b w z j (\<lambda>k. (cs ! k \<and> xkh b (ext3 t (xcut \<pi> k j)))
                            \<or> (\<not> cs ! k \<and> xkh b (ext3 u (xcut \<pi> k j))))"
      using j by (intro xws_cong) (auto simp del: ext3.simps simp add: xcut_if ck)
    then have R: "xws b w z j (\<lambda>k. xkh b (ext3 (TIf c t u) (xcut \<pi> k j)))
        \<longleftrightarrow> xws b w z j (\<lambda>k. cs ! k \<and> xkh b (ext3 t (xcut \<pi> k j)))
            \<or> xws b w z j (\<lambda>k. \<not> cs ! k \<and> xkh b (ext3 u (xcut \<pi> k j)))"
      unfolding xws_or .
    show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TIf c t u) (xcut \<pi> k j)))"
      unfolding R rj[OF j] by (simp add: xifc_def xokD(4)[OF p j] xokD(4)[OF q j] M[OF jl])
  next
    fix j assume j: "j < length \<pi>"
    show "xY (?rs ! j) = ext3 (TIf c t u) [\<pi> ! j]"
      unfolding rj[OF j] using j cs by (auto simp: xifc_def xokD(5)[OF p j] xokD(5)[OF q j] st_def)
  qed
qed

lemma xok_then:
  assumes lw: "length w = length \<pi>"
    and p: "xok t \<pi> w z ps"
    and q: "xok u \<pi> (map (\<lambda>(p, w). xdone p w) (zip ps w)) z qs"
  shows "xok (TThen t u) \<pi> w z (map (\<lambda>(p, q). xthenc p q) (zip ps qs))" (is "xok _ _ _ _ ?rs")
proof -
  let ?W = "map (\<lambda>(p, w). xdone p w) (zip ps w)"
  have lp: "length ps = length \<pi>" using p by (rule xokD(1))
  have lq: "length qs = length \<pi>" using q by (rule xokD(1))
  have rj: "?rs ! j = xthenc (ps ! j) (qs ! j)" if "j < length \<pi>" for j using that lp lq by simp
  have W: "xkh b (?W ! l) \<longleftrightarrow> (\<exists>k\<le>l. xlive z k l \<and> xkh b (w ! k) \<and> xkh b (mem3 t (xcut \<pi> k l) Done))"
    if "l < length \<pi>" for l b
  proof -
    have wl: "?W ! l = xdone (ps ! l) (w ! l)" using that lp lw by simp
    have "xkh b (?W ! l) \<longleftrightarrow> (\<exists>m. xws b w z l (\<lambda>k. xkh b (mem3m t (xcut \<pi> k l) Done m)))
        \<or> (xkh b (w ! l) \<and> (\<exists>m. xkh b (mem3m t [\<pi> ! l] Done m)))"
      unfolding wl by (simp add: xdone_def xokD(2,3)[OF p that])
    also have "\<dots> \<longleftrightarrow> xws b w z l (\<lambda>k. xkh b (mem3 t (xcut \<pi> k l) Done))
        \<or> (xkh b (w ! l) \<and> xkh b (mem3 t (xcut \<pi> l l) Done))"
      unfolding xmem3 xcut_one[OF that] xws_def by blast
    also have "\<dots> \<longleftrightarrow> (\<exists>k\<le>l. xlive z k l \<and> xkh b (w ! k) \<and> xkh b (mem3 t (xcut \<pi> k l) Done))"
      by (rule xws_le[symmetric])
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule xokI)
    show "length ?rs = length \<pi>" using lp lq by simp
  next
    fix j b r m assume j: "j < length \<pi>"
    let ?T = "\<lambda>k r m. xkh b (mem3m t (xcut \<pi> k j) r m)"
    let ?U = "\<lambda>l. xkh b (mem3m u (xcut \<pi> l j) r m)"
    have A: "xws b w z j (\<lambda>k. xkh b (mem3m (TThen t u) (xcut \<pi> k j) r m))
        = xws b w z j (\<lambda>k. (\<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?U l)
              \<or> (\<exists>m1 m2. mmax m1 m2 = m \<and> ?T k Done m1 \<and> xkh b (mem3m u [\<pi> ! j] r m2))
              \<or> (r \<noteq> Done \<and> ?T k r m))"
      using j by (intro xws_cong xcut_then) simp_all
    have B: "xws b w z j (\<lambda>k. (\<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?U l)
              \<or> (\<exists>m1 m2. mmax m1 m2 = m \<and> ?T k Done m1 \<and> xkh b (mem3m u [\<pi> ! j] r m2))
              \<or> (r \<noteq> Done \<and> ?T k r m))
        \<longleftrightarrow> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?U l)
          \<or> (\<exists>m1 m2. mmax m1 m2 = m \<and> xws b w z j (\<lambda>k. ?T k Done m1) \<and> xkh b (mem3m u [\<pi> ! j] r m2))
          \<or> (r \<noteq> Done \<and> xws b w z j (\<lambda>k. ?T k r m))"
      unfolding xws_def by blast
    have C: "xws b ?W z j ?U
        \<longleftrightarrow> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?U l)"
      using j by (intro xws_comp W) simp
    show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TThen t u) (xcut \<pi> k j) r m))"
      unfolding A B C[symmetric] rj[OF j] xthenc_S xokD(2)[OF p j] xokD(2)[OF q j] xokD(3)[OF q j]
      by blast
  next
    fix j r m assume j: "j < length \<pi>"
    show "xget (xI (?rs ! j)) r m = mem3m (TThen t u) [\<pi> ! j] r m"
    proof (rule xkh_eqI)
      fix b
      show "xkh b (xget (xI (?rs ! j)) r m) = xkh b (mem3m (TThen t u) [\<pi> ! j] r m)"
        unfolding rj[OF j] xthenc_I xone_then xokD(3)[OF p j] xokD(3)[OF q j] by blast
    qed
  next
    fix j b assume j: "j < length \<pi>"
    let ?E = "\<lambda>k. xkh b (ext3 t (xcut \<pi> k j))"
    let ?V = "\<lambda>l. xkh b (ext3 u (xcut \<pi> l j))"
    have A: "xws b w z j (\<lambda>k. xkh b (ext3 (TThen t u) (xcut \<pi> k j)))
        = xws b w z j (\<lambda>k. ?E k \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?V l))"
      using j by (intro xws_cong xcut_then_ext) simp_all
    have B: "xws b w z j (\<lambda>k. ?E k \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?V l))
        \<longleftrightarrow> xws b w z j ?E
          \<or> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?V l)
          \<or> xws b w z j (\<lambda>k. xkh b (mem3 t (xcut \<pi> k j) Done) \<and> ?V j)"
      by (rule xws_split)
    have C: "xws b ?W z j ?V
        \<longleftrightarrow> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> xkh b (mem3 t (xcut \<pi> k l) Done) \<and> ?V l)"
      using j by (intro xws_comp W) simp
    have D: "xws b w z j (\<lambda>k. xkh b (mem3 t (xcut \<pi> k j) Done) \<and> ?V j)
        \<longleftrightarrow> (\<exists>m. xws b w z j (\<lambda>k. xkh b (mem3m t (xcut \<pi> k j) Done m))) \<and> xkh b (ext3 u [\<pi> ! j])"
      unfolding xmem3 xcut_one[OF j] xws_def by blast
    show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TThen t u) (xcut \<pi> k j)))"
      unfolding A B C[symmetric] D rj[OF j] xthenc_X xokD(2)[OF p j] xokD(4)[OF p j] xokD(4)[OF q j]
        xokD(5)[OF q j]
      by blast
  next
    fix j assume j: "j < length \<pi>"
    show "xY (?rs ! j) = ext3 (TThen t u) [\<pi> ! j]"
    proof (rule xkh_eqI)
      fix b
      show "xkh b (xY (?rs ! j)) = xkh b (ext3 (TThen t u) [\<pi> ! j])"
        unfolding rj[OF j] xthenc_Y xone_then_ext xmem3 xokD(3)[OF p j] xokD(5)[OF p j] xokD(5)[OF q j]
        by blast
    qed
  qed
qed

lemma xok_unless:
  assumes so: "sorted (map tstamp \<pi>)" and lw: "length w = length \<pi>" and lz: "length z = length \<pi>"
    and cs: "cs = map (\<lambda>e. eval c (sta e) = Some True) \<pi>"
    and p: "xok t \<pi> w (map (\<lambda>(z, c). z \<or> c) (zip z cs)) ps"
    and q: "xok u \<pi> (map (\<lambda>(p, w, c). if c then kor (xX p) (kand w (xY p)) else Some False)
                           (zip ps (zip w cs))) z qs"
  shows "xok (TUnless t c u) \<pi> w z
           (map (\<lambda>(p, q, c, l). xunlc p q c l) (zip ps (zip qs (zip cs (xlv w z)))))"
    (is "xok _ _ _ _ ?rs")
proof -
  let ?z = "map (\<lambda>(z, c). z \<or> c) (zip z cs)"
  let ?W = "map (\<lambda>(p, w, c). if c then kor (xX p) (kand w (xY p)) else Some False) (zip ps (zip w cs))"
  have lc: "length cs = length \<pi>" using cs by simp
  have lp: "length ps = length \<pi>" using p by (rule xokD(1))
  have lq: "length qs = length \<pi>" using q by (rule xokD(1))
  have rj: "?rs ! j = xunlc (ps ! j) (qs ! j) (cs ! j) (xlv w z ! j)" if "j < length \<pi>" for j
    using that lp lq lc lw lz by simp
  have Z: "xlive ?z k j \<longleftrightarrow> xlive z k j \<and> xlive cs k j" if "j \<le> length \<pi>" for k j
    using that lz lc by (intro xlive_or) simp_all
  have W: "xkh b (?W ! l) \<longleftrightarrow> (\<exists>k\<le>l. xlive z k l \<and> xkh b (w ! k) \<and> cs ! l \<and> xlive cs k l
                                     \<and> xkh b (ext3 t (xcut \<pi> k l)))"
    if "l < length \<pi>" for l b
  proof -
    have ll: "l \<le> length \<pi>" using that by simp
    have wl: "?W ! l = (if cs ! l then kor (xX (ps ! l)) (kand (w ! l) (xY (ps ! l))) else Some False)"
      using that lp lw lc by simp
    have "xkh b (?W ! l) \<longleftrightarrow> cs ! l \<and> (xws b w ?z l (\<lambda>k. xkh b (ext3 t (xcut \<pi> k l)))
                                        \<or> (xkh b (w ! l) \<and> xkh b (ext3 t (xcut \<pi> l l))))"
      unfolding wl by (auto simp: xokD(4,5)[OF p that] xcut_one[OF that])
    also have "\<dots> \<longleftrightarrow> cs ! l \<and> (\<exists>k\<le>l. xlive ?z k l \<and> xkh b (w ! k) \<and> xkh b (ext3 t (xcut \<pi> k l)))"
      unfolding xws_le ..
    also have "\<dots> \<longleftrightarrow> (\<exists>k\<le>l. xlive z k l \<and> xkh b (w ! k) \<and> cs ! l \<and> xlive cs k l
                             \<and> xkh b (ext3 t (xcut \<pi> k l)))"
      unfolding Z[OF ll] by blast
    finally show ?thesis .
  qed
  show ?thesis
  proof (rule xokI)
    show "length ?rs = length \<pi>" using lp lq lc lw lz by simp
  next
    fix j b r m assume j: "j < length \<pi>"
    have jl: "j \<le> length \<pi>" using j by simp
    let ?T = "\<lambda>k. xkh b (mem3m t (xcut \<pi> k j) r m)"
    let ?X = "\<lambda>k l. xkh b (ext3 t (xcut \<pi> k l))"
    let ?G = "\<lambda>l. \<exists>r'. kappa r' = r \<and> xkh b (mem3m u (xcut \<pi> l j) r' m)"
    have A: "xws b w z j (\<lambda>k. xkh b (mem3m (TUnless t c u) (xcut \<pi> k j) r m))
        = xws b w z j (\<lambda>k. (?T k \<and> xlive cs k j)
              \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> (cs ! l \<and> xlive cs k l \<and> ?X k l) \<and> ?G l))"
      using j cs by (intro xws_cong xcut_unless_cs) simp_all
    have B: "xws b w z j (\<lambda>k. (?T k \<and> xlive cs k j)
              \<or> (\<exists>l. k \<le> l \<and> l \<le> j \<and> (cs ! l \<and> xlive cs k l \<and> ?X k l) \<and> ?G l))
        \<longleftrightarrow> xws b w z j (\<lambda>k. ?T k \<and> xlive cs k j)
          \<or> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> (cs ! l \<and> xlive cs k l \<and> ?X k l) \<and> ?G l)
          \<or> xws b w z j (\<lambda>k. (cs ! j \<and> xlive cs k j \<and> ?X k j) \<and> ?G j)"
      by (rule xws_split)
    have C1: "xws b w z j (\<lambda>k. ?T k \<and> xlive cs k j) \<longleftrightarrow> xws b w ?z j ?T"
      unfolding xws_def Z[OF jl] by blast
    have C2: "xws b ?W z j ?G
        \<longleftrightarrow> xws b w z j (\<lambda>k. \<exists>l. k \<le> l \<and> l < j \<and> (cs ! l \<and> xlive cs k l \<and> ?X k l) \<and> ?G l)"
      using j by (intro xws_comp W) simp
    have C2': "xws b ?W z j ?G
        \<longleftrightarrow> (\<exists>r'. kappa r' = r \<and> xws b ?W z j (\<lambda>l. xkh b (mem3m u (xcut \<pi> l j) r' m)))"
      unfolding xws_def by blast
    have C3: "xws b w z j (\<lambda>k. (cs ! j \<and> xlive cs k j \<and> ?X k j) \<and> ?G j)
        \<longleftrightarrow> cs ! j \<and> xws b w ?z j (\<lambda>k. ?X k j) \<and> (\<exists>r'. kappa r' = r \<and> xkh b (mem3m u [\<pi> ! j] r' m))"
      unfolding xws_def Z[OF jl] xcut_one[OF j] by blast
    show "xkh b (xget (xS (?rs ! j)) r m) = xws b w z j (\<lambda>k. xkh b (mem3m (TUnless t c u) (xcut \<pi> k j) r m))"
      unfolding A B C1 C2[symmetric] C2' C3 rj[OF j] xunlc_S xokD(2)[OF p j] xokD(4)[OF p j]
        xokD(2)[OF q j] xokD(3)[OF q j]
      by blast
  next
    fix j r m assume j: "j < length \<pi>"
    have cj: "cs ! j \<longleftrightarrow> eval c (sta (\<pi> ! j)) = Some True" using j cs by simp
    show "xget (xI (?rs ! j)) r m = mem3m (TUnless t c u) [\<pi> ! j] r m"
    proof (rule xkh_eqI)
      fix b
      show "xkh b (xget (xI (?rs ! j)) r m) = xkh b (mem3m (TUnless t c u) [\<pi> ! j] r m)"
        unfolding rj[OF j] xunlc_I xone_unless cj xokD(3)[OF p j] xokD(5)[OF p j] xokD(3)[OF q j]
        by blast
    qed
  next
    fix j b assume j: "j < length \<pi>"
    have "xws b w z j (\<lambda>k. xkh b (ext3 (TUnless t c u) (xcut \<pi> k j))) = xws b w z j (\<lambda>k. \<not> b \<and> True)"
      using so j by (intro xws_cong) (simp del: ext3.simps add: xcut_unless_ext)
    then have R: "xws b w z j (\<lambda>k. xkh b (ext3 (TUnless t c u) (xcut \<pi> k j))) \<longleftrightarrow> \<not> b \<and> xkh b (xlv w z ! j)"
      unfolding xws_const xws_True[OF lw lz j] .
    show "xkh b (xX (?rs ! j)) = xws b w z j (\<lambda>k. xkh b (ext3 (TUnless t c u) (xcut \<pi> k j)))"
      unfolding R rj[OF j] by (auto simp: xunlc_def)
  next
    fix j assume j: "j < length \<pi>"
    show "xY (?rs ! j) = ext3 (TUnless t c u) [\<pi> ! j]"
      unfolding rj[OF j] by (simp add: xunlc_def is_trace_def)
  qed
qed

theorem xtm_ok:
  fixes \<pi> :: "('n, 'v :: value_order, 't :: linorder, 's, 'a) trace"
  assumes so: "sorted (map tstamp \<pi>)"
  shows "length w = length \<pi> \<Longrightarrow> length z = length \<pi> \<Longrightarrow> xok t \<pi> w z (xtm t \<pi> w z)"
proof (induction t arbitrary: w z)
  case (TMust s a)
  show ?case unfolding xtm.simps using so TMust.prems by (rule xok_must)
next
  case (TMay s a c)
  show ?case unfolding xtm.simps Let_def using so TMay.prems refl by (rule xok_may)
next
  case (TMustNot s a c)
  show ?case unfolding xtm.simps Let_def using so TMustNot.prems refl refl by (rule xok_mustnot)
next
  case (TOr t u)
  show ?case unfolding xtm.simps by (intro xok_or TOr.IH TOr.prems)
next
  case (TThen t u)
  have p: "xok t \<pi> w z (xtm t \<pi> w z)" using TThen.prems by (rule TThen.IH(1))
  have q: "xok u \<pi> (map (\<lambda>(p, w). xdone p w) (zip (xtm t \<pi> w z) w)) z
            (xtm u \<pi> (map (\<lambda>(p, w). xdone p w) (zip (xtm t \<pi> w z) w)) z)"
    using xokD(1)[OF p] TThen.prems by (intro TThen.IH(2)) simp_all
  show ?case unfolding xtm.simps Let_def using TThen.prems(1) p q by (rule xok_then)
next
  case (TUnless t c u)
  let ?cs = "map (\<lambda>e. eval c (sta e) = Some True) \<pi>"
  let ?ps = "xtm t \<pi> w (map (\<lambda>(z, c). z \<or> c) (zip z ?cs))"
  have p: "xok t \<pi> w (map (\<lambda>(z, c). z \<or> c) (zip z ?cs)) ?ps"
    using TUnless.prems by (intro TUnless.IH(1)) simp_all
  have q: "xok u \<pi> (map (\<lambda>(p, w, c). if c then kor (xX p) (kand w (xY p)) else Some False)
                           (zip ?ps (zip w ?cs))) z
            (xtm u \<pi> (map (\<lambda>(p, w, c). if c then kor (xX p) (kand w (xY p)) else Some False)
                           (zip ?ps (zip w ?cs))) z)"
    using xokD(1)[OF p] TUnless.prems by (intro TUnless.IH(2)) simp_all
  show ?case unfolding xtm.simps Let_def using so TUnless.prems refl p q by (rule xok_unless)
next
  case (TAnd t u)
  show ?case unfolding xtm.simps using TAnd.prems by (rule xok_and)
next
  case (TIf c t u)
  let ?cs = "map (\<lambda>e. eval c (sta e) = Some True) \<pi>"
  have p: "xok t \<pi> (map (\<lambda>(w, c). if c then w else Some False) (zip w ?cs)) z
            (xtm t \<pi> (map (\<lambda>(w, c). if c then w else Some False) (zip w ?cs)) z)"
    using TIf.prems by (intro TIf.IH(1)) simp_all
  have q: "xok u \<pi> (map (\<lambda>(w, c). if c then Some False else w) (zip w ?cs)) z
            (xtm u \<pi> (map (\<lambda>(w, c). if c then Some False else w) (zip w ?cs)) z)"
    using TIf.prems by (intro TIf.IH(2)) simp_all
  show ?case unfolding xtm.simps Let_def using TIf.prems(1) refl p q by (rule xok_if)
next
  case TSkip
  show ?case unfolding xtm.simps by (rule xok_skip)
qed

text \<open>The line. \<open>xtop u \<pi>\<close> runs the pass with the weight true at entry 0 and false at every
  other entry and without marks, and joins at every entry the two tables, the second with the
  weight of the entry: on a trace in time order its table at entry \<open>j\<close> is the membership with
  a mode of the prefix of the trace up to \<open>j\<close> (\<open>xtop_nth\<close>). \<open>xpst\<close> carries along these
  tables whether a prefix has reached a prohibition (\<open>held_upto\<close>) and gives at every entry the
  step of the status (\<open>xpst_pstep\<close>), and \<open>xstat\<close> stops at the first entry whose step is not
  \<open>Some None\<close>, as \<open>status\<close> does with \<open>find\<close> (\<open>xstat_status\<close>). \<open>xrun\<close> does both in one
  reading of the list of the tables: \<open>xstp\<close> is one step of \<open>xpst\<close>, with the value that it
  carries taken apart by cases as in \<open>xlf\<close> (\<open>xstp_eq\<close>), and \<open>xrun\<close> gives the status that
  \<open>xstat\<close> gives and with it the last table of the list (\<open>xrun_xstat\<close>).
  \<open>xcomp\<close> is the line, with the status and the last table from \<open>xrun\<close>: the three memberships
  are read from the last table. \<open>composite_line_xcomp\<close> is the code equation of
  \<open>composite_line\<close>: \<open>xcomp\<close> on a trace that is not empty and in time order, and the right side
  of the definition on any other. Every trace in the sense of \<open>is_trace\<close> passes the test
  (\<open>xcomp_trace\<close>).\<close>

definition xtop where
  "xtop u \<pi> = (let w = Some True # map (\<lambda>e. Some False) (tl \<pi>) in
     map (\<lambda>(p, w). xmk (\<lambda>r m. kor (xget (xS p) r m) (kand w (xget (xI p) r m))))
         (zip (xtm u \<pi> w (map (\<lambda>e. False) \<pi>)) w))"

lemma xtop_ok:
  fixes \<pi> :: "('n, 'v :: value_order, 't :: linorder, 's, 'a) trace"
  assumes "sorted (map tstamp \<pi>)" "\<pi> \<noteq> []"
  shows "xok u \<pi> (Some True # map (\<lambda>e. Some False) (tl \<pi>)) (map (\<lambda>e. False) \<pi>)
           (xtm u \<pi> (Some True # map (\<lambda>e. Some False) (tl \<pi>)) (map (\<lambda>e. False) \<pi>))"
  using assms by (intro xtm_ok) simp_all

lemma xtop_length:
  fixes \<pi> :: "('n, 'v :: value_order, 't :: linorder, 's, 'a) trace"
  assumes "sorted (map tstamp \<pi>)" "\<pi> \<noteq> []"
  shows "length (xtop u \<pi>) = length \<pi>"
  using xokD(1)[OF xtop_ok[OF assms, of u]] assms(2) by (simp add: xtop_def Let_def)

lemma xtop_nth:
  fixes \<pi> :: "('n, 'v :: value_order, 't :: linorder, 's, 'a) trace"
  assumes so: "sorted (map tstamp \<pi>)" and j: "j < length \<pi>"
  shows "xget (xtop u \<pi> ! j) r m = mem3m u (take (Suc j) \<pi>) r m"
proof (rule xkh_eqI)
  fix b
  let ?w = "Some True # map (\<lambda>e. Some False) (tl \<pi>)"
  let ?z = "map (\<lambda>e. False) \<pi>"
  let ?ps = "xtm u \<pi> ?w ?z"
  have ne: "\<pi> \<noteq> []" using j by auto
  have ok: "xok u \<pi> ?w ?z ?ps" using so ne by (rule xtop_ok)
  have lw: "length ?w = length \<pi>" using ne by simp
  have w0: "xkh b (?w ! k) \<longleftrightarrow> k = 0" if "k < length \<pi>" for k
    using that by (cases k) simp_all
  have lv: "xlive ?z k j" for k using j by (simp add: xlive_def)
  have S: "xws b ?w ?z j P \<longleftrightarrow> 0 < j \<and> P 0" for P
  proof -
    have "xlive ?z k j \<and> xkh b (?w ! k) \<and> P k \<longleftrightarrow> k = 0 \<and> P 0" if "k < j" for k
      using that j lv w0[of k] by auto
    then show ?thesis unfolding xws_def by blast
  qed
  have tj: "xtop u \<pi> ! j
      = xmk (\<lambda>r m. kor (xget (xS (?ps ! j)) r m) (kand (?w ! j) (xget (xI (?ps ! j)) r m)))"
    using j lw xokD(1)[OF ok] by (simp add: xtop_def Let_def)
  have "xkh b (xget (xtop u \<pi> ! j) r m)
      \<longleftrightarrow> (0 < j \<and> xkh b (mem3m u (xcut \<pi> 0 j) r m)) \<or> (j = 0 \<and> xkh b (mem3m u [\<pi> ! j] r m))"
    unfolding tj by (simp add: xokD(2,3)[OF ok j] w0[OF j] S)
  also have "\<dots> \<longleftrightarrow> xkh b (mem3m u (xcut \<pi> 0 j) r m)"
    using j by (cases j) (simp_all add: xcut_one)
  finally show "xkh b (xget (xtop u \<pi> ! j) r m) = xkh b (mem3m u (take (Suc j) \<pi>) r m)"
    by (simp add: xcut_zero)
qed

definition xpst where
  "xpst ts = xscan (\<lambda>h t. kor h (kor (xget t Done Held) (xget t Interrupted Held)))
                   (\<lambda>h t. step (xany (xget t Violated)) h (xget t Interrupted Exec) (xget t Done Exec))
                   (Some False) ts"

lemma xpst_pstep:
  fixes \<pi> :: "('n, 'v :: value_order, 't :: linorder, 's, 'a) trace"
  assumes so: "sorted (map tstamp \<pi>)" and ne: "\<pi> \<noteq> []"
  shows "xpst (xtop u \<pi>) = map (pstep u \<pi>) [0..<length \<pi>]"
proof (rule nth_equalityI)
  have lt: "length (xtop u \<pi>) = length \<pi>" using so ne by (rule xtop_length)
  show "length (xpst (xtop u \<pi>)) = length (map (pstep u \<pi>) [0..<length \<pi>])"
    by (simp add: xpst_def lt)
  fix j assume "j < length (xpst (xtop u \<pi>))"
  then have j: "j < length \<pi>" by (simp add: xpst_def lt)
  have g: "xget (xtop u \<pi> ! i) r = mem3m u (take (Suc i) \<pi>) r" if "i < length \<pi>" for i r
    by (rule ext) (rule xtop_nth[OF so that])
  have h: "fold (\<lambda>t h. kor h (kor (xget t Done Held) (xget t Interrupted Held)))
             (take (Suc j) (xtop u \<pi>)) (Some False)
        = held_upto u \<pi> j"
  proof (rule xkh_eqI)
    fix b
    have "(\<exists>t \<in> set (take (Suc j) (xtop u \<pi>)). xkh b (kor (xget t Done Held) (xget t Interrupted Held)))
        \<longleftrightarrow> (\<exists>i<Suc j. xkh b (kor (xget (xtop u \<pi> ! i) Done Held) (xget (xtop u \<pi> ! i) Interrupted Held)))"
      using j lt by (intro ex_set_take) simp
    also have "\<dots> \<longleftrightarrow> (\<exists>i<Suc j. xkh b (hstep u (take (Suc i) \<pi>)))"
      using j by (intro ex_cong1 conj_cong refl) (simp add: g hstep_def)
    finally show "xkh b (fold (\<lambda>t h. kor h (kor (xget t Done Held) (xget t Interrupted Held)))
                           (take (Suc j) (xtop u \<pi>)) (Some False))
        = xkh b (held_upto u \<pi> j)"
      unfolding xkh_fold held_upto_def xkh_upt by simp
  qed
  show "xpst (xtop u \<pi>) ! j = map (pstep u \<pi>) [0..<length \<pi>] ! j"
    using j by (simp add: xpst_def xscan_nth lt h pstep_def g xany_mem3m)
qed

fun xstat :: "nat \<Rightarrow> outcome option option list \<Rightarrow> cstatus" where
  "xstat k [] = COpen"
| "xstat k (p # ps) = (case p of None \<Rightarrow> CUnknown | Some None \<Rightarrow> xstat (Suc k) ps
     | Some (Some r) \<Rightarrow> CAt r k)"

lemma xstat_find:
  "xstat i (map f [i..<n])
     = (case find (\<lambda>k. f k \<noteq> Some None) [i..<n] of None \<Rightarrow> COpen
        | Some k \<Rightarrow> (case f k of Some (Some r) \<Rightarrow> CAt r k | _ \<Rightarrow> CUnknown))"
proof (induction "n - i" arbitrary: i)
  case 0
  then show ?case by simp
next
  case (Suc d)
  then have "i < n" by simp
  then have u: "[i..<n] = i # [Suc i..<n]" by (rule upt_conv_Cons)
  have ih: "xstat (Suc i) (map f [Suc i..<n])
     = (case find (\<lambda>k. f k \<noteq> Some None) [Suc i..<n] of None \<Rightarrow> COpen
        | Some k \<Rightarrow> (case f k of Some (Some r) \<Rightarrow> CAt r k | _ \<Rightarrow> CUnknown))"
    using Suc.hyps(2) by (intro Suc.hyps(1)) simp
  show ?case unfolding u by (simp add: ih split: option.split)
qed

lemma xstat_status:
  fixes \<pi> :: "('n, 'v :: value_order, 't :: linorder, 's, 'a) trace"
  assumes "sorted (map tstamp \<pi>)" "\<pi> \<noteq> []"
  shows "xstat 0 (xpst (xtop u \<pi>)) = status u \<pi>"
  unfolding xpst_pstep[OF assms] xstat_find status_def ..

definition xstp where
  "xstp h t =
     (case kor h (kor (xget t Done Held) (xget t Interrupted Held)) of
        None \<Rightarrow> (None, step (xany (xget t Violated)) None (xget t Interrupted Exec) (xget t Done Exec))
      | Some b \<Rightarrow> (Some b, step (xany (xget t Violated)) (Some b) (xget t Interrupted Exec) (xget t Done Exec)))"

lemma xstp_eq:
  "xstp h t = (kor h (kor (xget t Done Held) (xget t Interrupted Held)),
               step (xany (xget t Violated)) (kor h (kor (xget t Done Held) (xget t Interrupted Held)))
                    (xget t Interrupted Exec) (xget t Done Exec))"
proof (cases "kor h (kor (xget t Done Held) (xget t Interrupted Held))")
  case None
  show ?thesis unfolding xstp_def None by simp
next
  case (Some b)
  show ?thesis unfolding xstp_def Some by simp
qed

fun xrun where
  "xrun k h l [] = (COpen, l)"
| "xrun k h l (t # ts) =
     (case xstp h t of (h', p) \<Rightarrow>
        (case p of None \<Rightarrow> (CUnknown, last (t # ts))
         | Some None \<Rightarrow> xrun (Suc k) h' t ts
         | Some (Some r) \<Rightarrow> (CAt r k, last (t # ts))))"

lemma xrun_xstat:
  "xrun k h l ts =
     (xstat k (xscan (\<lambda>h t. kor h (kor (xget t Done Held) (xget t Interrupted Held)))
                     (\<lambda>h t. step (xany (xget t Violated)) h (xget t Interrupted Exec) (xget t Done Exec))
                     h ts),
      if ts = [] then l else last ts)"
proof (induction ts arbitrary: k h l)
  case Nil
  show ?case by simp
next
  case (Cons t ts)
  show ?case by (simp add: xstp_eq Cons.IH Let_def split: option.split)
qed

definition xcomp :: "nat \<Rightarrow> (path, atom, name, act) tm option \<Rightarrow> ctrace \<Rightarrow> line" where
  "xcomp n t \<pi> = (case t of None \<Rightarrow> LComposite n None None None CUnknown
     | Some u \<Rightarrow> (case xrun 0 (Some False) (xmk (\<lambda>r m. None)) (xtop u \<pi>) of (c, l) \<Rightarrow>
          LComposite n (xany (xget l Done)) (xany (xget l Interrupted)) (xany (xget l Violated)) c))"

lemma composite_line_xcomp [code]:
  "composite_line n t \<pi> =
     (if \<pi> \<noteq> [] \<and> xordered (map tstamp \<pi>) then xcomp n t \<pi>
      else (case t of None \<Rightarrow> LComposite n None None None CUnknown
            | Some u \<Rightarrow> LComposite n (mem3 u \<pi> Done) (mem3 u \<pi> Interrupted) (mem3 u \<pi> Violated)
                                  (status u \<pi>)))"
proof (cases "\<pi> \<noteq> [] \<and> xordered (map tstamp \<pi>)")
  case True
  then have ne: "\<pi> \<noteq> []" and so: "sorted (map tstamp \<pi>)" by (simp_all add: xordered_sorted)
  show ?thesis
  proof (cases t)
    case None
    then show ?thesis using True by (simp add: composite_line_def xcomp_def)
  next
    case (Some u)
    have lt: "length (xtop u \<pi>) = length \<pi>" using so ne by (rule xtop_length)
    have tne: "xtop u \<pi> \<noteq> []" using lt ne by auto
    have la: "xget (last (xtop u \<pi>)) r = mem3m u \<pi> r" for r
    proof (rule ext)
      fix m
      have "last (xtop u \<pi>) = xtop u \<pi> ! (length \<pi> - 1)" using tne lt by (simp add: last_conv_nth)
      moreover have "xget (xtop u \<pi> ! (length \<pi> - 1)) r m = mem3m u (take (Suc (length \<pi> - 1)) \<pi>) r m"
        using so ne by (intro xtop_nth) simp_all
      ultimately show "xget (last (xtop u \<pi>)) r m = mem3m u \<pi> r m" using ne by simp
    qed
    have ru: "xrun 0 (Some False) (xmk (\<lambda>r m. None)) (xtop u \<pi>) = (xstat 0 (xpst (xtop u \<pi>)), last (xtop u \<pi>))"
      using tne by (simp add: xrun_xstat xpst_def)
    show ?thesis using True Some
      by (simp add: composite_line_def xcomp_def ru la xany_mem3m xstat_status[OF so ne])
  qed
next
  case False
  show ?thesis unfolding composite_line_def if_not_P[OF False] ..
qed

lemma xcomp_trace: "is_trace \<pi> \<Longrightarrow> composite_line n t \<pi> = xcomp n t \<pi>"
  by (simp add: composite_line_xcomp is_trace_def xordered_sorted)


section \<open>Export\<close>

text \<open>The only \<open>export_code\<close> of formal/core: the evaluator \<open>run_xe\<close> with the twelve
  constructors of its table, and everything that TRIEL_Exec exports, under the module name
  \<open>TRIEL\<close>. \<open>Main.hs\<close> of the evaluator calls \<open>run_xe\<close>; with no derived factors the
  table is empty and \<open>run_xe [] = run\<close> (\<open>run_xe_conservative\<close>).\<close>

export_code run_xe WSliding WCalendar EvAct EvArrive XSum XTot XCnt XRecent XRunning XOver XSince XPast
  run Spec Fdecl Act ArgName ArgVal Pen PVal PAdd PSub PMul PNeg num_of
  PAmount PUndefined PNegative RNotify RPenalty
  SMust SMustNot SMay SThen SOr SAnd SUnless SOnBreach SIf SSkip SRef SMustElse DAt DAfter DFactor
  Notify Penalty Terminate CureBy EscalateTo
  ETrue EFalse EEq ELt ELe ENot EAnd EOr EImp EPresent VConst VName VDefault
  Always Eventually Next SInv SEventuallyWithin TPrim TOptional TRecord PBool PInt PDec PStr PTime
  ABool ANum AStr ATime dec_atom quotient_of Atom Nom fmap_of_list Deontic Arrival Tick
  Must May MustNot
  LTimeOrder LActivation LBlock LTypes LMust LMustNot LMay LMustElse LOnBreach LComposite LInvariant LMonitor
  CAt COpen CUnknown Done Interrupted Violated
  check_action enforce
  EFulfilled EPending EElse
  SFulfilled SPending SBreached NoContinuation Terminated Cure Escalated
  Fulfilled Breached Pending
  integer_of_nat nat_of_integer int_of_integer integer_of_int
  in Haskell module_name TRIEL

end
