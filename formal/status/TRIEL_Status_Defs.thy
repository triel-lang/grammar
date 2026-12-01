(*  Title:      TRIEL_Status_Defs.thy
    Purpose:    The definitions of part 1 of the statuses of facts: a status kept beside a
                value on one state, commands on values and statuses, and the freshness of a
                factor under MAX_AGE and ON_STALE BLOCK read as a status. Written by the
                maintainers; its SHA-256 is checked in .github/workflows/status.yml.
*)

theory TRIEL_Status_Defs
  imports TRIEL_Core.TRIEL_Core TRIEL_Core.TRIEL_Trace TRIEL_Core.TRIEL_Breach TRIEL_Core.TRIEL_Exec
begin

section \<open>Part A: values and associated status names\<close>

text \<open>An extended state is a pair: the values, as in the core, and the statuses. A status name
  has a type of its own, so the name of a status need not be the name of a value.\<close>

type_synonym ('n, 'v, 'm, 'k) xstate = "('n, 'v) state \<times> ('m \<rightharpoonup> 'k)"

datatype ('n, 'v, 'm, 'k) xexpr =
    XBase "('n, 'v) expr"
  | XStatus 'm 'k
  | XNot "('n, 'v, 'm, 'k) xexpr"
  | XAnd "('n, 'v, 'm, 'k) xexpr" "('n, 'v, 'm, 'k) xexpr"
  | XOr "('n, 'v, 'm, 'k) xexpr" "('n, 'v, 'm, 'k) xexpr"

text \<open>The status atom is total, like the indicator E of the core.\<close>

primrec xeval :: "('n, 'v :: value_order, 'm, 'k) xexpr \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> bool option" where
  "xeval (XBase e) \<xi> = eval e (fst \<xi>)"
| "xeval (XStatus m k) \<xi> = Some (snd \<xi> m = Some k)"
| "xeval (XNot \<phi>) \<xi> = knot (xeval \<phi> \<xi>)"
| "xeval (XAnd \<phi> \<psi>) \<xi> = kand (xeval \<phi> \<xi>) (xeval \<psi> \<xi>)"
| "xeval (XOr \<phi> \<psi>) \<xi> = kor (xeval \<phi> \<xi>) (xeval \<psi> \<xi>)"

text \<open>The second reading of the status atom: undefined while the status is not set.\<close>

primrec xeval_b :: "('n, 'v :: value_order, 'm, 'k) xexpr \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> bool option" where
  "xeval_b (XBase e) \<xi> = eval e (fst \<xi>)"
| "xeval_b (XStatus m k) \<xi> = (case snd \<xi> m of None \<Rightarrow> None | Some k' \<Rightarrow> Some (k' = k))"
| "xeval_b (XNot \<phi>) \<xi> = knot (xeval_b \<phi> \<xi>)"
| "xeval_b (XAnd \<phi> \<psi>) \<xi> = kand (xeval_b \<phi> \<xi>) (xeval_b \<psi> \<xi>)"
| "xeval_b (XOr \<phi> \<psi>) \<xi> = kor (xeval_b \<phi> \<xi>) (xeval_b \<psi> \<xi>)"

primrec status_free :: "('n, 'v, 'm, 'k) xexpr \<Rightarrow> bool" where
  "status_free (XBase e) = True"
| "status_free (XStatus m k) = False"
| "status_free (XNot \<phi>) = status_free \<phi>"
| "status_free (XAnd \<phi> \<psi>) = (status_free \<phi> \<and> status_free \<psi>)"
| "status_free (XOr \<phi> \<psi>) = (status_free \<phi> \<and> status_free \<psi>)"

primrec xpresent_free :: "('n, 'v, 'm, 'k) xexpr \<Rightarrow> bool" where
  "xpresent_free (XBase e) = present_free e"
| "xpresent_free (XStatus m k) = True"
| "xpresent_free (XNot \<phi>) = xpresent_free \<phi>"
| "xpresent_free (XAnd \<phi> \<psi>) = (xpresent_free \<phi> \<and> xpresent_free \<psi>)"
| "xpresent_free (XOr \<phi> \<psi>) = (xpresent_free \<phi> \<and> xpresent_free \<psi>)"

primrec lower :: "('n, 'v, 'm, 'k) xexpr \<Rightarrow> ('n, 'v) expr" where
  "lower (XBase e) = e"
| "lower (XStatus m k) = ETrue"
| "lower (XNot \<phi>) = ENot (lower \<phi>)"
| "lower (XAnd \<phi> \<psi>) = EAnd (lower \<phi>) (lower \<psi>)"
| "lower (XOr \<phi> \<psi>) = EOr (lower \<phi>) (lower \<psi>)"

subsection \<open>Commands\<close>

datatype ('n, 'v) vcmd = SetVal 'n 'v | DelVal 'n
datatype ('m, 'k) scmd = SetStat 'm 'k | DelStat 'm
datatype ('n, 'v, 'm, 'k) cmd = VC "('n, 'v) vcmd" | SC "('m, 'k) scmd" | Joint 'n 'v 'm 'k

primrec vstep :: "('n, 'v) vcmd \<Rightarrow> ('n, 'v) state \<Rightarrow> ('n, 'v) state" where
  "vstep (SetVal x v) \<sigma> = \<sigma>(x \<mapsto> v)"
| "vstep (DelVal x) \<sigma> = \<sigma>(x := None)"

primrec sstep :: "('m, 'k) scmd \<Rightarrow> ('m \<rightharpoonup> 'k) \<Rightarrow> ('m \<rightharpoonup> 'k)" where
  "sstep (SetStat m k) \<tau> = \<tau>(m \<mapsto> k)"
| "sstep (DelStat m) \<tau> = \<tau>(m := None)"

text \<open>One step acts on the pair. Its definition does not use the projections below.\<close>

primrec xstep :: "('n, 'v, 'm, 'k) cmd \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> ('n, 'v, 'm, 'k) xstate" where
  "xstep (VC c) \<xi> = (vstep c (fst \<xi>), snd \<xi>)"
| "xstep (SC c) \<xi> = (fst \<xi>, sstep c (snd \<xi>))"
| "xstep (Joint x v m k) \<xi> = ((fst \<xi>)(x \<mapsto> v), (snd \<xi>)(m \<mapsto> k))"

definition exec :: "('n, 'v, 'm, 'k) cmd list \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> ('n, 'v, 'm, 'k) xstate" where
  "exec cs \<xi> = fold xstep cs \<xi>"

definition exec_v :: "('n, 'v) vcmd list \<Rightarrow> ('n, 'v) state \<Rightarrow> ('n, 'v) state" where
  "exec_v cs \<sigma> = fold vstep cs \<sigma>"

definition exec_s :: "('m, 'k) scmd list \<Rightarrow> ('m \<rightharpoonup> 'k) \<Rightarrow> ('m \<rightharpoonup> 'k)" where
  "exec_s cs \<tau> = fold sstep cs \<tau>"

primrec vpart1 :: "('n, 'v, 'm, 'k) cmd \<Rightarrow> ('n, 'v) vcmd list" where
  "vpart1 (VC c) = [c]"
| "vpart1 (SC c) = []"
| "vpart1 (Joint x v m k) = [SetVal x v]"

primrec spart1 :: "('n, 'v, 'm, 'k) cmd \<Rightarrow> ('m, 'k) scmd list" where
  "spart1 (VC c) = []"
| "spart1 (SC c) = [c]"
| "spart1 (Joint x v m k) = [SetStat m k]"

definition vpart :: "('n, 'v, 'm, 'k) cmd list \<Rightarrow> ('n, 'v) vcmd list" where
  "vpart cs = concat (map vpart1 cs)"

definition spart :: "('n, 'v, 'm, 'k) cmd list \<Rightarrow> ('m, 'k) scmd list" where
  "spart cs = concat (map spart1 cs)"

subsection \<open>Commands with a side effect\<close>

text \<open>RedSetVal sets a value and, as a side effect chosen by f, a status; by its form it is a
  value command, and its projections are those of SetVal. RedSetStat sets a status and, as a
  side effect chosen by g, a value; by its form it is a status command, and its projections are
  those of SetStat.\<close>

datatype ('n, 'v, 'm, 'k) rcmd = Plain "('n, 'v, 'm, 'k) cmd" | RedSetVal 'n 'v | RedSetStat 'm 'k

primrec rstep :: "('n \<Rightarrow> 'v \<Rightarrow> ('m \<times> 'k) option) \<Rightarrow> ('m \<Rightarrow> 'k \<Rightarrow> ('n \<times> 'v) option)
    \<Rightarrow> ('n, 'v, 'm, 'k) rcmd \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> ('n, 'v, 'm, 'k) xstate" where
  "rstep f g (Plain c) \<xi> = xstep c \<xi>"
| "rstep f g (RedSetVal x v) \<xi> =
     ((fst \<xi>)(x \<mapsto> v), (case f x v of None \<Rightarrow> snd \<xi> | Some (m, k) \<Rightarrow> (snd \<xi>)(m \<mapsto> k)))"
| "rstep f g (RedSetStat m k) \<xi> =
     ((case g m k of None \<Rightarrow> fst \<xi> | Some (x, v) \<Rightarrow> (fst \<xi>)(x \<mapsto> v)), (snd \<xi>)(m \<mapsto> k))"

definition rexec :: "('n \<Rightarrow> 'v \<Rightarrow> ('m \<times> 'k) option) \<Rightarrow> ('m \<Rightarrow> 'k \<Rightarrow> ('n \<times> 'v) option)
    \<Rightarrow> ('n, 'v, 'm, 'k) rcmd list \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> ('n, 'v, 'm, 'k) xstate" where
  "rexec f g cs \<xi> = fold (rstep f g) cs \<xi>"

primrec rvpart1 :: "('n, 'v, 'm, 'k) rcmd \<Rightarrow> ('n, 'v) vcmd list" where
  "rvpart1 (Plain c) = vpart1 c"
| "rvpart1 (RedSetVal x v) = [SetVal x v]"
| "rvpart1 (RedSetStat m k) = []"

primrec rspart1 :: "('n, 'v, 'm, 'k) rcmd \<Rightarrow> ('m, 'k) scmd list" where
  "rspart1 (Plain c) = spart1 c"
| "rspart1 (RedSetVal x v) = []"
| "rspart1 (RedSetStat m k) = [SetStat m k]"

definition rvpart :: "('n, 'v, 'm, 'k) rcmd list \<Rightarrow> ('n, 'v) vcmd list" where
  "rvpart cs = concat (map rvpart1 cs)"

definition rspart :: "('n, 'v, 'm, 'k) rcmd list \<Rightarrow> ('m, 'k) scmd list" where
  "rspart cs = concat (map rspart1 cs)"

subsection \<open>A condition whose evaluation has a side effect\<close>

text \<open>The evaluation of SSet m k gives true and sets the status m to k, as a function
  procedure with a side effect would. Operands are evaluated from left to right.\<close>

datatype ('n, 'v, 'm, 'k) sexpr =
    SBase "('n, 'v) expr"
  | SStatus 'm 'k
  | SSet 'm 'k
  | SAnd "('n, 'v, 'm, 'k) sexpr" "('n, 'v, 'm, 'k) sexpr"

primrec seval :: "('n, 'v :: value_order, 'm, 'k) sexpr \<Rightarrow> ('n, 'v, 'm, 'k) xstate \<Rightarrow> bool option \<times> ('n, 'v, 'm, 'k) xstate" where
  "seval (SBase e) \<xi> = (eval e (fst \<xi>), \<xi>)"
| "seval (SStatus m k) \<xi> = (Some (snd \<xi> m = Some k), \<xi>)"
| "seval (SSet m k) \<xi> = (Some True, (fst \<xi>, (snd \<xi>)(m \<mapsto> k)))"
| "seval (SAnd a b) \<xi> =
     (let (p, \<xi>\<^sub>1) = seval a \<xi>; (q, \<xi>\<^sub>2) = seval b \<xi>\<^sub>1 in (kand p q, \<xi>\<^sub>2))"


section \<open>Part B: freshness as a status\<close>

datatype fstatus = Fresh | Stale

text \<open>The status of freshness of a factor under ON_STALE BLOCK, read from the trace; none for
  any other factor.\<close>

definition fstat :: "('f \<Rightarrow> int option) \<Rightarrow> ('f list, 'v, 's, 'a) itrace \<Rightarrow> nat \<Rightarrow> 'f \<Rightarrow> fstatus option" where
  "fstat M \<pi> j f = (case M f of None \<Rightarrow> None | Some m \<Rightarrow> Some (if fresh m [f] \<pi> j then Fresh else Stale))"

text \<open>Reading a value through the status of its factor. The definition uses neither the trace,
  nor M, nor fresh, nor blockp.\<close>

definition read_through :: "('f list, 'v) state \<Rightarrow> ('f \<Rightarrow> fstatus option) \<Rightarrow> ('f list, 'v) state" where
  "read_through \<sigma> \<tau> p = (case p of [] \<Rightarrow> \<sigma> p | f # q \<Rightarrow> if \<tau> f = Some Stale then None else \<sigma> p)"

end
