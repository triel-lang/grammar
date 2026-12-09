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

lemma term_line_xbreach [code]:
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
