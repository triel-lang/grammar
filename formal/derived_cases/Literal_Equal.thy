(*  Title:      Literal_Equal.thy
    Purpose:    The code equations of the equality of string literals that code_simp needs
                for the lemmas of TRIEL_Derived_Cases.thy.
    SPDX-License-Identifier: Apache-2.0

Written by hand. The code equations of String.literal are on its constructors 0 (the empty
literal, STR '''') and String.Literal (a character and the rest). Isabelle/HOL
(HOL/String.thy) gives a code equation of HOL.equal on literals only for two non-empty
literals (String.equal_literal); the target languages use their own equality, and NBE has
x = x <-> True. code_simp rewrites with the code equations alone, so it reduces
STR ''ab'' = STR ''ab'' only to STR '''' = STR '''', and STR ''a'' = STR ''ab'' only to
STR '''' = STR ''b'': the comparison of two equal names, or of a name with a longer one that
begins with it, is never decided, and the evaluator compares names from its first step.

The four lemmas below are the code equations of HOL.equal on literals, one for each pair of
constructors. They are theorems, proved here, so they change no value. Code equations
declared in a theory replace those that the theory inherits for the same constant, so the
equation of two non-empty literals, String.equal_literal, is stated again, and all four are
in force together. The export of the evaluator (formal/core) does not see this theory, and
in the target languages HOL.equal on literals is their own equality.
*)

theory Literal_Equal
  imports TRIEL_Core.TRIEL_Derived_Exec
begin

text \<open>Two non-empty literals: as String.equal_literal of HOL/String.thy, with HOL.equal for
  the rest of the literals.\<close>

lemma literal_equal_Literal_Literal [code]: "HOL.equal (String.Literal b0 b1 b2 b3 b4 b5 b6 s) (String.Literal a0 a1 a2 a3 a4 a5 a6 r) \<longleftrightarrow> (b0 \<longleftrightarrow> a0) \<and> (b1 \<longleftrightarrow> a1) \<and> (b2 \<longleftrightarrow> a2) \<and> (b3 \<longleftrightarrow> a3) \<and> (b4 \<longleftrightarrow> a4) \<and> (b5 \<longleftrightarrow> a5) \<and> (b6 \<longleftrightarrow> a6) \<and> HOL.equal (s::String.literal) r"
  by (simp add: equal_eq)

text \<open>Two empty literals are equal; an empty literal and a non-empty one are not.\<close>

lemma literal_equal_empty_empty [code]: "HOL.equal (STR '''') (STR '''') \<longleftrightarrow> True"
  by (simp add: equal_eq)

lemma literal_equal_empty_Literal [code]: "HOL.equal (STR '''') (String.Literal b0 b1 b2 b3 b4 b5 b6 s) \<longleftrightarrow> False"
  by (simp add: equal_eq)

lemma literal_equal_Literal_empty [code]: "HOL.equal (String.Literal b0 b1 b2 b3 b4 b5 b6 s) (STR '''') \<longleftrightarrow> False"
  by (simp add: equal_eq)

end
