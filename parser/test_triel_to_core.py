"""Tests of the translator to the formal core and of the scenario driver.

Run from the repository root:  python3 -m pytest parser/test_triel_to_core.py
The scenario tests need the evaluator binary (see parser/triel_eval.py); they
are skipped when it is not built.
With TRIEL_REQUIRE_EVALUATOR=1 in the environment they fail instead.
"""
import functools
import itertools
import os
import re
import subprocess
import sys
import unicodedata
from pathlib import Path

import pytest
from lark import UnexpectedInput

sys.path.insert(0, str(Path(__file__).parent))
import triel_host  # noqa: E402
import triel_to_core  # noqa: E402
from triel_to_core import (HIDDEN_NAMES, INVISIBLE_CHARACTERS, RULES, Items, OneReading, TwoReadings,  # noqa: E402
                           classify, hidden_characters, hidden_fault, iso_seconds, read_specification, sexp,
                           translate, two_readings)
from triel_eval import ScenarioError, default_evaluator, find_spec, read_scenario, read_sexp, scenario_input  # noqa: E402

REPO = Path(__file__).resolve().parent.parent
PARSER = REPO / "parser"


def spec(terms="a MUST b", factors="f : Boolean METADATA", invariants="i : ALWAYS(f)",
         decl=""):
    return (f"SPECIFICATION t VERSION 1.0.0 {decl}\n"
            "SUBJECTS { a : PARTY, b2 : PARTY }\n"
            f"TERMS {{ {terms} }}\nFACTORS {{ {factors} }}\nINVARIANTS {{ {invariants} }}\n")


def core(src):
    tr = translate(src)
    assert not tr.rejected, tr.rejected
    return sexp(tr.core)


def rejected(src):
    return sorted(translate(src).rejected)


# --- the rule table -------------------------------------------------------

def test_rule_table_covers_the_grammar():
    text = (PARSER / "triel.lark").read_text(encoding="utf-8")
    rules = set(re.findall(r"^([a-z_][a-z0-9_]*)\s*:", text, flags=re.M))
    assert rules == set(RULES)


# --- classification of the examples --------------------------------------

def test_classification_of_the_examples(monkeypatch):
    monkeypatch.chdir(REPO)
    out, ok = classify(["examples"])
    assert ok
    expected = (REPO / "examples/core/classification.expected").read_text(encoding="utf-8").splitlines()
    assert out == expected


# --- the documents name only what the theories define ---------------------

THEORY_DEF = re.compile(
    r"(?:lemma|theorem|corollary|proposition|definition|fun|primrec|function|inductive|"
    r"abbreviation|datatype|locale|type_synonym|lemmas|inductive_cases|class)\s+"
    r"(?:\([^)]*\)\s*|'[a-z]+\s+)?([A-Za-z_][A-Za-z0-9_']*)")


def theory_names():
    names = set()
    for f in (REPO / "formal/core").glob("*.thy"):
        text = f.read_text(encoding="utf-8")
        names.update(THEORY_DEF.findall(text))
        names.update(re.findall(r"fixes\s+([a-z]\w*)", text))
        names.update(re.findall(r"\n\s*and\s+([a-z]\w*)\s*::", text))
        names.update(re.findall(r"\n\s*(?:\||and)?\s*([a-z]\w*)\s*:\s*\"", text))
    return names


# Lower-case words in backquotes in these documents that are not names of the theories:
# HOL and Isabelle names, files and tools, and words of the examples.
NOT_THEORY_NAMES = {"filter", "find", "fmap", "export_code", "sorry", "oops", "lualatex",
                    "build.log", "false", "age", "pay", "num",
                    "true", "axiomatization", "quick_and_dirty", "skip_proofs"}


@pytest.mark.parametrize("doc", ["formal/core/CORE.md", "FOUNDATIONS.md", "OPEN_PROBLEMS.md"])
def test_documents_cite_defined_names(doc):
    """Every lower-case identifier of two or more letters in backquotes, such as
    `run_noninterference` or `interleaving.total_and`, is a theorem, definition, type
    or parameter of the theories in formal/core, or a rule of the grammar: the
    documents cannot cite a theorem that is not there."""
    names = theory_names() | set(RULES)
    text = re.sub(r"```.*?```", "", (REPO / doc).read_text(encoding="utf-8"), flags=re.S)
    cited = {w for w in re.findall(r"`([^`\n]+)`", text)
             if re.fullmatch(r"[a-z][A-Za-z0-9_]+(\.[a-z][A-Za-z0-9_]*)?", w)}
    missing = sorted(w for w in cited
                     if w.split(".")[-1] not in names and w not in NOT_THEORY_NAMES)
    assert missing == []


# --- translation rules ----------------------------------------------------

def test_boolean_factor_as_condition_is_visible():
    assert '(always (eq (name (path "f")) (const (bool true))))' in core(spec())


def test_not_equal_is_visible():
    c = core(spec(invariants='i : ALWAYS(g != "x")', factors="g : String METADATA"))
    assert '(not (eq (name (path "g")) (const (str "x"))))' in c


# NOT is the keyword only as a word of its own: a name that begins with NOT is a
# name, whether or not the rest of it is declared too (section 11 of the EBNF).
@pytest.mark.parametrize("name, other", [("NOTIFIED", "IFIED"), ("NOTIFIED", "f"), ("NOT1", "f")])
@pytest.mark.parametrize("cond, expected", [
    ("@", '(always (eq (name (path "@")) (const (bool true))))'),
    ("NOT @", '(always (not (eq (name (path "@")) (const (bool true)))))'),
])
def test_name_that_begins_with_not_is_a_name(cond, expected, name, other):
    c = core(spec(invariants=f"i : ALWAYS({cond.replace('@', name)})",
                  factors=f"{name} : Boolean METADATA, {other} : Boolean METADATA"))
    assert expected.replace("@", name) in c


# The same holds for every keyword (section 12 of triel.lark): a name, a number, a
# truth value and NOT never begin in the middle of a word, so a keyword and what
# would be left of the name after it are never read in place of the name. The term
# duty and the factor late are declared here, so that they could be.
KEYWORD_NAMES = {"REFduty": "Boolean", "REFDUTY": "Boolean", "EXECUTEduty": "Boolean", "IFlate": "Boolean",
                 "WHENlate": "Boolean", "IFtrue": "Boolean", "IFfalse": "Boolean", "falseORlate": "Boolean",
                 "trueANDlate": "Boolean", "falseORfalse": "Boolean", "falseOR1": "Integer"}


def keyword_spec(terms="a MUST_NOT pay", invariants="i : ALWAYS(flag)", names=KEYWORD_NAMES):
    """A specification with the term duty, the factors flag, late and n, and a factor of each of the names."""
    factors = {"flag": "Boolean", "late": "Boolean", "n": "Decimal", **names}
    return spec(terms=f"duty := b2 MUST report; {terms}", invariants=invariants,
                factors=", ".join(f"{name} : {type_} METADATA" for name, type_ in factors.items()))


def with_conditions(expected):
    """expected with each <x> written as the condition that the factor x is true."""
    return re.sub(r"<(\w+)>", r'(eq (name (path "\1")) (const (bool true)))', expected)


@pytest.mark.parametrize("block, text, expected", [
    ("terms", "a MUST_NOT pay WHEN flag OR REFduty", '(must_not "a" "pay" (or <flag> <REFduty>))'),
    ("terms", "a MUST_NOT pay WHEN flag AND REFduty", '(must_not "a" "pay" (and <flag> <REFduty>))'),
    ("terms", "DUTY := b2 MUST file; a MUST_NOT pay WHEN flag OR REFDUTY",
     '(must_not "a" "pay" (or <flag> <REFDUTY>))'),
    ("terms", "a MUST_NOT pay WHEN flag OR EXECUTEduty", '(must_not "a" "pay" (or <flag> <EXECUTEduty>))'),
    ("terms", "a MUST_NOT pay WHEN flag AND EXECUTEduty", '(must_not "a" "pay" (and <flag> <EXECUTEduty>))'),
    *[("terms", f"a MUST_NOT pay WHEN flag OR {name} THEN b2 MUST ship",
       f'(then (must_not "a" "pay" (or <flag> <{name}>)) (must "b2" "ship" (none) (none)))')
      for name in ("IFlate", "WHENlate", "IFtrue", "IFfalse")],
    ("terms", "a MUST_NOT pay WHEN falseORlate", '(must_not "a" "pay" <falseORlate>)'),
    ("terms", "a MUST_NOT pay WHEN flag AND falseORlate", '(must_not "a" "pay" (and <flag> <falseORlate>))'),
    ("terms", "a MUST_NOT pay WHEN trueANDlate", '(must_not "a" "pay" <trueANDlate>)'),
    ("terms", "a MUST_NOT pay WHEN falseORfalse", '(must_not "a" "pay" <falseORfalse>)'),
    ("terms", "a MUST_NOT pay WHEN falseOR1 == 2",
     '(must_not "a" "pay" (eq (name (path "falseOR1")) (const (int 2))))'),
    ("invariants", "i : ALWAYS(falseORlate)", '(invariant "i" (always <falseORlate>))'),
])
def test_name_that_begins_with_a_keyword_is_a_name(block, text, expected):
    assert with_conditions(expected) in core(keyword_spec(**{block: text}))


@pytest.mark.parametrize("rest, then, expected", [
    ("duty", "", '(must_not "a" "pay" (or <flag> <@>))'),
    ("late", " THEN b2 MUST ship",
     '(then (must_not "a" "pay" (or <flag> <@>)) (must "b2" "ship" (none) (none)))'),
])
def test_every_reserved_word_begins_a_name(rest, then, expected):
    """Every word of the two lists of reserved words of the grammar, followed by the
    name of a term and by the name of a factor: one specification with all the names."""
    lists = re.findall(r"\(\?!\(\?:([A-Za-z0-9_|]+)\)\\b\)", (PARSER / "triel.lark").read_text(encoding="utf-8"))
    assert len(lists) == 2
    names = [word + rest for words in lists for word in words.split("|")]
    c = core(keyword_spec(terms="; ".join(f"a MUST_NOT pay WHEN flag OR {name}{then}" for name in names),
                          names=dict.fromkeys(names, "Boolean")))
    terms = " ".join(with_conditions(expected.replace("@", name)) for name in names)
    assert f'(terms (must "b2" "report" (none) (none)) {terms})' in c


@pytest.mark.parametrize("glued, apart", [
    ("a MUST_NOT pay WHENflag", "a MUST_NOT pay WHEN(flag)"),
    ("a MUST_NOT pay WHEN flag ORlate", "a MUST_NOT pay WHEN(flag)OR(late)"),
    ("a MUST_NOT pay WHEN flag ANDNOT late", "a MUST_NOT pay WHEN(flag)AND(NOT(late))"),
    ("a MUSTpay", "a MUST{-c-}pay"),
    ("a MUST pay WITHIN5 DAYS", "a MUST pay WITHIN 5DAYS"),
    ("a MUST_NOT pay WHEN flag OR1.5 == n", "a MUST_NOT pay WHEN n>12.50OR flag"),
    ("a MUST_NOT pay WHENtrue", "a MUST_NOT pay WHEN late==true OR true==late OR n>5AND flag"),
    ("a MUST_NOT pay WHEN falseOR late", "a MUST_NOT pay WHEN(false)OR late"),
])
def test_keyword_glued_to_the_next_word_is_no_keyword(glued, apart):
    """A keyword glued to a name, a number, a truth value or NOT after it does not parse.
    At a sign, and between a number and a keyword after it, no space is needed."""
    with pytest.raises(UnexpectedInput):
        translate(keyword_spec(glued))
    assert core(keyword_spec(apart))


# --- two hyphens begin a comment, and {- one of several lines --------------
#
# The end of section 12 of the EBNF, and MINUS, COMMENT and ML_COMMENT of triel.lark.
# The words of a comment may have the shape of an expression, and what stands after
# the comment may be able to follow them: PENALTY 1000 -- rent, a new line, and a
# second handler was read as 1000 - (-rent). A comment is no part of the text: with
# the comment the translation is that of the text with a space in its place.
COMMENT_FACTORS = "stop : Boolean METADATA, rent : Integer METADATA, n : Integer METADATA"
THOUSAND = '(val (const (int 1000)))'
RENT = '(val (name (path "rent")))'
STOP = '(eq (name (path "stop")) (const (bool true)))'


def comment_spec(handler="NOTIFY b2", term="b2 MUST_NOT ship WHEN stop", factors="",
                 invariant="ALWAYS(PRESENT(stop))", terms=None):
    """A specification with a handler of a breach, a prohibition, the factors stop,
    rent and n, and an invariant; or with terms alone as its terms."""
    return spec(terms=terms or f"a MUST pay WITHIN 5 DAYS; a ON_BREACH {handler}; {term}",
                factors=COMMENT_FACTORS + factors, invariants=f"i : {invariant}", decl='CURRENCY: "EUR"')


@functools.lru_cache(maxsize=None)
def reading(src):
    """All that the translator gives for src, in one text: the reasons of a
    rejection, or the lines of the metadata and the core."""
    tr = translate(src)
    return "\n".join(["REJECTED", *sorted(tr.rejected)] if tr.rejected else [*tr.metadata, sexp(tr.core)])


def without_comments(src):
    """src with a space in place of each comment to the end of a line."""
    return re.sub(r"--[^\n]*\n", " ", src)


def penalty(amount):
    """The handler of comment_spec with this amount, no cap, and its second handler."""
    return f'(on_breach "a" (penalty {amount} (none)) (notify "b2"))'


@pytest.mark.parametrize("part, text, expected", [
    # after the amount of a penalty: a name, a number, a product, a bracket
    ("handler", "PENALTY 1000 -- rent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 --rent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 -- 5\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 --5\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 -- rent * 2\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 -- (rent)\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 --(rent)\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 --\trent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 -- rent -- n\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 -- rent\r\n, NOTIFY b2", penalty(THOUSAND)),
    # a cap or handlers that stand in the comment
    ("handler", "PENALTY 1000 -- rent CAP 5\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 -- rent, NOTIFY a, TERMINATE\n, NOTIFY b2", penalty(THOUSAND)),
    # directly after a number, a name or a bracket
    ("handler", "PENALTY 1000--rent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000--5\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY rent-- n\n, NOTIFY b2", penalty(RENT)),
    ("handler", "PENALTY (rent)--n\n, NOTIFY b2", penalty(RENT)),
    # on a line of its own, after a comment of several lines, after a bracket
    ("handler", "PENALTY 1000\n-- rent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 {- c -} -- rent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY (-- n\n -rent), NOTIFY b2", penalty(f"(neg {RENT})")),
    # before an amount that begins with a minus sign, before a factor of the amount
    ("handler", "PENALTY -- n\n -rent, NOTIFY b2", penalty(f"(neg {RENT})")),
    ("handler", "PENALTY rent -- 5\n * 2, NOTIFY b2", penalty(f"(mul {RENT} (val (const (int 2))))")),
    # three hyphens or more begin a comment too, also where the first could be a
    # minus sign, and so do two hyphens alone
    ("handler", "PENALTY 1000 --- rent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY 1000 ---- rent\n, NOTIFY b2", penalty(THOUSAND)),
    ("handler", "PENALTY --- n\n rent, NOTIFY b2", penalty(RENT)),
    ("handler", "PENALTY ---- n\n rent, NOTIFY b2", penalty(RENT)),
    ("handler", "PENALTY --\n rent, NOTIFY b2", penalty(RENT)),
    # in a condition, among the arguments of an action, in an invariant
    ("term", "b2 MUST_NOT ship WHEN n -- rent\n > 5", '(must_not "b2" "ship" (lt (const (int 5)) (name (path "n"))))'),
    ("term", "b2 MUST_NOT ship WHEN n > 5 -- rent\n OR stop",
     f'(must_not "b2" "ship" (or (lt (const (int 5)) (name (path "n"))) {STOP}))'),
    ("term", "b2 MUST_NOT ship(100 -- 5\n, 7) WHEN stop", f'(must_not "b2" (action "ship" (int 100) (int 7)) {STOP})'),
    ("invariant", "ALWAYS(n -- rent\n <= 5)", '(always (le (name (path "n")) (const (int 5))))'),
    # before a number of the metadata
    ("factors", ", d : Decimal POLARITY --- n\n 1.0 THRESHOLD --- n\n 0.5 SENSITIVITY_BOUND --- n\n 2",
     "METADATA POLARITY d 1.0\nMETADATA THRESHOLD d 0.5\nMETADATA SENSITIVITY_BOUND d 2\n"),
])
def test_two_hyphens_begin_a_comment(part, text, expected):
    src = comment_spec(**{part: text})
    assert expected in reading(src)
    assert reading(src) == reading(without_comments(src))


@pytest.mark.parametrize("amount, expected", [
    ("1000 - -rent", f"(sub {THOUSAND} (neg {RENT}))"),
    ("1000 -(-rent)", f"(sub {THOUSAND} (neg {RENT}))"),
    ("1000 -\n-rent", f"(sub {THOUSAND} (neg {RENT}))"),
    ("1000-\t-rent", f"(sub {THOUSAND} (neg {RENT}))"),
    ("1000 -{- c -}-rent", f"(sub {THOUSAND} (neg {RENT}))"),
    ("1000 - - -rent", f"(sub {THOUSAND} (neg (neg {RENT})))"),
    ("- -rent", f"(neg (neg {RENT}))"),
    ("1000 - -- n\n -rent", f"(sub {THOUSAND} (neg {RENT}))"),
    # one minus sign: with and without spaces, before a comment, at a bracket
    ("1000 - rent", f"(sub {THOUSAND} {RENT})"),
    ("1000-rent", f"(sub {THOUSAND} {RENT})"),
    ("1000 -{- n -}rent", f"(sub {THOUSAND} {RENT})"),
    ("1000 - -- n\n rent", f"(sub {THOUSAND} {RENT})"),
    ("(rent)-(rent)", f"(sub {RENT} {RENT})"),
    ("-rent", f"(neg {RENT})"),
    ("(-rent)", f"(neg {RENT})"),
])
def test_minus_signs_that_are_apart_are_minus_signs(amount, expected):
    """Two minus signs with a space, a new line, a bracket or a comment of several
    lines between them are two minus signs, and a hyphen alone is one."""
    assert penalty(expected) in core(comment_spec(handler=f"PENALTY {amount}, NOTIFY b2"))


def test_a_negative_number_is_read_as_before():
    """In a condition, in the metadata, and directly after the bracket of a set."""
    tr = translate(spec(
        terms="a MUST_NOT ship WHEN n == -1 OR n<-5", invariants="i : ALWAYS(PRESENT(n))",
        decl='PROOF_SYSTEM: PLONK CURVE: "bn254"',
        factors="n : Integer METADATA, d : Decimal POLARITY -1.0 THRESHOLD -0.5 SENSITIVITY_BOUND -2, "
                "z : ZK<Integer> PROVES(self IN SET {-5, 3}, self IN RANGE [-5, -1], self >= -18) METADATA"))
    assert not tr.rejected
    assert ('(must_not "a" "ship" (or (eq (name (path "n")) (const (int -1))) '
            '(lt (name (path "n")) (const (int -5)))))') in sexp(tr.core)
    assert tr.metadata[-6:] == ["METADATA POLARITY d -1.0", "METADATA THRESHOLD d -0.5",
                                "METADATA SENSITIVITY_BOUND d -2", "METADATA PROVES z self IN SET {-5, 3}",
                                "METADATA PROVES z self IN RANGE [-5, -1]", "METADATA PROVES z self >= -18"]


@pytest.mark.parametrize("amounts", ["1000 --\n rent", "1000 --- n\n rent", "1000 --rent\n rent"])
def test_two_hyphens_join_no_amounts(amounts):
    """Two amounts with only a comment between them are a syntax error, not a sum;
    with a plus sign on the second line they are one."""
    with pytest.raises(UnexpectedInput):
        translate(comment_spec(handler=f"PENALTY {amounts}, NOTIFY b2"))
    joined = amounts.replace("\n", "\n +")
    assert penalty(f"(add {THOUSAND} {RENT})") in core(comment_spec(handler=f"PENALTY {joined}, NOTIFY b2"))


# The places where a hyphen may stand: up to two characters before it and after it.
AROUND = ["".join(c) for k in range(3) for c in itertools.product('- n5.(){}">,;*\t\n', repeat=k)]


def terminals():
    """The terminals of the grammar: their names and their patterns."""
    return [(x.name, re.compile(x.pattern.to_regexp())) for x in triel_to_core.parser().terminals]


def test_only_a_comment_begins_at_two_hyphens():
    """No terminal of the grammar but COMMENT matches at the first of two hyphens,
    whatever stands before them and after them, so a comment has one reading. A
    rule with a new "-" in it would bring the second reading back: every minus sign
    of the grammar is MINUS. Directly after a bracket nothing matches there, not
    even COMMENT: the two hyphens belong to {-."""
    near = [x for x in AROUND if len(x) < 2]
    places = [*itertools.product(AROUND, near), *itertools.product(near, AROUND)]
    at_a_hyphen = [(name, pattern) for name, pattern in terminals()
                   if any(pattern.match(a + "-" + b, len(a)) for a, b in places)]
    assert {"MINUS", "ADD_OP", "COMMENT"} <= {name for name, _ in at_a_hyphen}
    for name, pattern in at_a_hyphen:
        for a, b in itertools.product(AROUND, AROUND):
            if name != "COMMENT" or a.endswith("{"):
                assert not pattern.match(a + "--" + b, len(a)), (name, a + "--" + b)


def test_a_hyphen_alone_is_a_minus_sign_but_not_directly_after_a_bracket():
    """MINUS, and ADD_OP with it, match a hyphen with no hyphen beside it, whatever
    else stands around it (an arrow -> is left aside); directly after a bracket
    only directly before a digit, since {- begins a comment everywhere else."""
    patterns = dict(terminals())
    for name in ("MINUS", "ADD_OP"):
        for a, b in itertools.product(AROUND, AROUND):
            if a.endswith("-") or b.startswith(("-", ">")):
                continue
            minus = not a.endswith("{") or b.startswith("5")
            assert bool(patterns[name].match(a + "-" + b, len(a))) == minus, (name, a + "-" + b)


# A comment that begins with {-- stands before the bracket of TERMS, and the first
# term on the line of the bracket: read as a bracket and a comment to the end of the
# line, the first term was lost with nothing said. Which reading the Earley parser
# took depended on the terms, so the same four terms stand in every order.
BLOCK_TERMS = ["a MUST_NOT pay WHEN rent > 100", "b2 MUST ship WITHIN 5 DAYS", "a MUST_NOT pay WHEN stop",
               "b2 MUST_NOT sign WHEN n <= 5 OR stop"]
BLOCK_NOTES = ["{-- the limits of a --}", "{--- the limits ---}", "{--}"]


def block_spec(note, order):
    """The terms in this order, the first on the line of the bracket, and note before the bracket."""
    return comment_spec(terms=f"{order[0]};\n " + "; ".join(order[1:])).replace("TERMS {", f"TERMS {note} {{")


@pytest.mark.parametrize("k, order", list(enumerate(itertools.permutations(BLOCK_TERMS)))[::2])
def test_a_comment_that_begins_with_a_bracket_and_two_hyphens_takes_no_term(k, order):
    with_note = reading(block_spec(BLOCK_NOTES[k // 2 % len(BLOCK_NOTES)], order))
    assert with_note.count("(must") == len(BLOCK_TERMS)
    assert with_note == reading(block_spec("", order))


# A set that begins with a negative number, {-5, 3}, and after it a comment that
# ends with -} before the bracket of a later set: read as the beginning of a
# comment, {-5 took the factors up to that -} with it.
SETS = spec(terms="a MUST_NOT pay WHEN paid > 100", invariants="i : ALWAYS(paid >= 0)",
            decl='PROOF_SYSTEM: PLONK CURVE: "bn254"',
            factors="paid : Integer METADATA,\n level : ZK<Integer> PROVES(self IN SET {-5, 3}) METADATA,\n"
                    " total : Integer METADATA MAX_AGE 1 DAY ON_STALE BLOCK,\n"
                    " zone : ZK<Integer> PROVES(self IN SET {- one zone -} {1}) METADATA")
SETS_LINE = SETS.replace("{- one zone -}", "-- the old zone -}\n ")


@pytest.mark.parametrize("sets", [SETS, SETS_LINE])
def test_a_bracket_and_a_minus_sign_before_a_digit_begin_no_comment(sets):
    assert "{-5, 3}" in sets and "-}" in sets
    got = reading(sets)
    assert "METADATA PROVES level self IN SET {-5, 3}\n" in got and "METADATA PROVES zone self IN SET {1}\n" in got
    assert re.findall(r'factor "(\w+)"', got) == ["paid", "level", "total", "zone"]
    assert got == reading(sets.replace("{-5, 3}", "{ -5, 3}"))


# What is a syntax error, each with a text that says the same rightly. A comment of
# several lines that is not ended, or holds the beginning of another, went on to the
# end of the next one, and what stood between them was lost with nothing said. The
# {- of one that begins directly before a digit, or that has a } or a line break in
# it and stands before a bracket, may have been meant as a bracket.
@pytest.mark.parametrize("part, wrong, right, expected", [
    # not ended: {- a note, {-} and {-- a note, each before a later comment
    ("terms", "a MUST b; {- a note\n b2 MUST c; {- a note -} a MUST d",
     "a MUST b; {- a note -}\n b2 MUST c; {- a note -} a MUST d", '(must "b2" "c" (none) (none))'),
    ("terms", "a MUST b; {-} b2 MUST c; {- a note -} a MUST d",
     "a MUST b; {--} b2 MUST c; {- a note -} a MUST d", '(must "b2" "c" (none) (none))'),
    ("factors", "r : Record {-- a note\n x : Integer } METADATA, s : Record {- a note -} { y : Integer } METADATA",
     "r : Record { -- a note\n x : Integer } METADATA, s : Record {- a note -} { y : Integer } METADATA",
     '(factor "s" (record ("y" (prim int))) (none))'),
    # {-- a note with no -} after it at all
    ("factors", "r : Record {-- a note\n x : Integer } METADATA", "r : Record { -- a note\n x : Integer } METADATA",
     '(factor "r" (record ("x" (prim int))) (none))'),
    # a comment that holds the beginning of another
    ("terms", "a MUST b; {- see {- the note -} b2 MUST c", "a MUST b; {- see the note -} b2 MUST c",
     '(must "b2" "c" (none) (none))'),
    ("terms", "a MUST b; {- see{-the note -} b2 MUST c", "a MUST b; {- see the note -} b2 MUST c",
     '(must "b2" "c" (none) (none))'),
    ("terms", "a MUST b; {- see {- the note -} above -} b2 MUST c", "a MUST b; {- see the note above -} b2 MUST c",
     '(must "b2" "c" (none) (none))'),
    # also where the second {- has the hyphen of the -} at the end
    ("terms", "a MUST b; {-{-} b2 MUST c", "a MUST b; {--} b2 MUST c", '(must "b2" "c" (none) (none))'),
    # a comment that begins directly before a digit
    ("note", "{-5 terms-}", "{- 5 terms -}", '(must "a" "b" (none) (none))'),
    # a comment with a } in it, or with a line break in it, before the bracket of TERMS
    ("note", "{- was { a MUST c } -}", "{- was a MUST c -}", '(must "a" "b" (none) (none))'),
    ("note", "{- the limits\n of a -}", "{- the limits of a -}", '(must "a" "b" (none) (none))'),
    ("note", "{-- the limits\n of a --}", "{-- the limits of a --}", '(must "a" "b" (none) (none))'),
    ("note", "{-- was { a MUST c } --}", "{-- was a MUST c --}", '(must "a" "b" (none) (none))'),
    ("note", "{- the limits\n of a -} -- now\n {- these -}", "{- the limits of a -} -- now\n {- these -}",
     '(must "a" "b" (none) (none))'),
    # the bracket of TERMS on a later line, in a comment that ends with -}
    ("terms block",
     "TERMS {-- the limits\n a MUST_NOT pay WHEN n > 100;\n b2 MUST report; -- was old -} {\n a MUST b }",
     "TERMS { -- the limits\n a MUST_NOT pay WHEN n > 100;\n b2 MUST report; -- was old -} {\n a MUST b }",
     '(must "b2" "report" (none) (none))'),
])
def test_a_comment_of_several_lines_that_is_an_error(part, wrong, right, expected):
    def text(x):
        if part == "note":
            return spec().replace("TERMS {", f"TERMS {x} {{")
        if part == "terms block":
            return re.sub(r"TERMS \{.*?\}\n", lambda _: x + "\n", comment_spec(), flags=re.S)
        return spec(**{part: x}) if part == "terms" else spec(factors="f : Boolean METADATA, " + x)
    with pytest.raises(UnexpectedInput):
        translate(text(wrong))
    assert expected in core(text(right))


@pytest.mark.parametrize("sets", [SETS, SETS_LINE])
@pytest.mark.parametrize("apart, right, numbers", [
    ("{- 5, 3}", "{ - 5, 3}", "{-5, 3}"),
    ("{-\n 5, 3}", "{\n -5, 3}", "{-5, 3}"),
    ("{- -- low\n 5, 3}", "{ - -- low\n 5, 3}", "{-5, 3}"),
    ("{-- low\n 5, 3}", "{ -- low\n 5, 3}", "{5, 3}"),
    ("{--\n -5, 3}", "{ --\n -5, 3}", "{-5, 3}"),
])
def test_a_set_with_its_minus_sign_apart_from_the_number_is_an_error(apart, right, numbers, sets):
    """After the bracket of a set a hyphen with a space, a new line or a comment
    after it, or a comment directly at the bracket: neither a set nor a comment.
    With a space after the bracket it is the set of these numbers."""
    with pytest.raises(UnexpectedInput):
        translate(sets.replace("{-5, 3}", apart))
    got = reading(sets.replace("{-5, 3}", right))
    assert f"METADATA PROVES level self IN SET {numbers}\n" in got
    assert re.findall(r'factor "(\w+)"', got) == ["paid", "level", "total", "zone"]


@pytest.mark.parametrize("place, note", [
    # a bracket, a space, and a comment to the end of the line
    ("after the bracket", " -- a note {- and\n"),
    ("after the bracket", " --- a note -}\n"),
    # before a bracket: a comment that begins with a space and a digit, or with hyphens
    ("before the bracket", "{- 5 days -}"),
    ("before the bracket", "{- 5,000 EUR -}"),
    ("before the bracket", "{- 5 -- the old limit -}"),
    ("before the bracket", "{--- 5, 6 ---}"),
    ("before the bracket", "{- one -} {- 1. two -} -- three\n {--}"),
    # where no bracket follows: a comment with a } or a line break in it
    ("after the bracket", "{- was { 5 } -}"),
    ("after the bracket", "{--\n SET {1};\n--}"),
    ("after the type", "{- was { 5 } -}"),
    ("after the type", "{---\n 5, 6\n ---}"),
    ("after the type", "{- a note -} -- } {\n {- of two\n lines -}"),
])
def test_a_comment_that_is_read_as_before(place, note):
    before, after, later = [note if place == x else ""
                            for x in ("before the bracket", "after the bracket", "after the type")]
    got = reading(spec(factors=f"f : Boolean METADATA, r : Record {before} {{{after} x : Integer }} {later} METADATA"))
    assert '(factor "r" (record ("x" (prim int))) (none))' in got
    assert got == reading(spec(factors="f : Boolean METADATA, r : Record { x : Integer } METADATA"))


# --- a text that can be read in two ways is a syntax error ------------------
#
# The Earley parser of lark cuts a text in every way that the grammar allows. Of two
# readings it took one and said nothing, and which one depended on the order and the
# number of the parts around the place. parser() of triel_to_core.py raises TwoReadings,
# a syntax error, before a tree is made of one of them (the end of section 12 of the
# EBNF). In the texts below the mark @ stands before the first word or sign that not
# every reading has, the place of the error; it is no part of the text.
TWO_FACTORS = "stop : Boolean METADATA, n : Integer METADATA, at : DateTime METADATA"
TWO_WAYS = "the text can be read in two ways"
GLUED = "a MUST_NOT pay WHEN stop OR @IFPRESENT(n) THEN b2 MUST ship"
SHIP = '(must "b2" "ship" (none) (none))'
CALLS = {"PRESENT(n)": '(present (path "n"))',
         "DEFAULT(n, 1) > 0": '(lt (const (int 0)) (default (path "n") (const (int 1))))',
         'DATETIME("2026-01-01T00:00:00Z") == at': '(eq (const (time 1767225600)) (name (path "at")))'}


def two_spec(terms="a MUST b", invariants="i : ALWAYS(stop)"):
    """A specification with the factors stop, n and at."""
    return spec(terms=terms, factors=TWO_FACTORS, invariants=invariants, decl='CURRENCY: "EUR"')


def mark_place(marked):
    """The line and the column, from 1, of the mark @ of a text."""
    before = marked[:marked.index("@")]
    return before.count("\n") + 1, len(before) - before.rfind("\n")


def two_readings_at_the_mark(marked, read=translate):
    """The text without its mark has two readings for read, at the place of the mark; the error."""
    with pytest.raises(TwoReadings) as e:
        read(marked.replace("@", ""))
    assert (e.value.line, e.value.column) == mark_place(marked)
    assert str(e.value) == "line %d, column %d: " % mark_place(marked) + TWO_WAYS
    return e.value


@pytest.mark.parametrize("word", ["IF", "WHEN"])
@pytest.mark.parametrize("call", CALLS)
@pytest.mark.parametrize("sign", ["OR", "AND"])
def test_if_or_when_glued_to_a_call_after_or_or_and_has_two_readings(sign, call, word):
    """IFPRESENT(n) after OR and before a THEN is the call of a function IFPRESENT in
    the condition before it, or the beginning of a second term, IF PRESENT(n) THEN.
    It was read as the second. With the space it is the second, read as it was; after
    AND, and after the amount of a penalty, where it was rejected in both readings,
    it is rejected as it was."""
    glued = f"a MUST_NOT pay WHEN stop {sign} @{word}{call} THEN b2 MUST ship"
    handler = glued.replace("a MUST_NOT pay WHEN stop", "a MUST pay WITHIN 5 DAYS; a ON_BREACH PENALTY 1000")
    two_readings_at_the_mark(two_spec(glued))
    two_readings_at_the_mark(two_spec(handler))
    apart, handler = (x.replace("@" + word, word + " ") for x in (glued, handler))
    if sign == "OR":
        assert f'(terms (or (must_not "a" "pay" {STOP}) (if {CALLS[call]} {SHIP} (skip))))' in core(two_spec(apart))
        assert rejected(two_spec(handler)) == ["ON_BREACH in a composite term"]
    else:
        assert rejected(two_spec(apart)) == rejected(two_spec(handler)) == ["AND (term)"]


LTL_GLUED = [(f"@{a}{call}", f"{a} {call}") for a in "FGX" for call in CALLS] + \
            [(f"@{a}{b}{rest}", f"{a} {b} {rest}")
             for a in "FGX" for b in "FGX" for rest in ("(stop)", " - n > 0", "PRESENT(n)")]


@pytest.mark.parametrize("glued, apart", LTL_GLUED)
def test_operators_of_ltl_glued_together_have_two_readings(glued, apart):
    """As an invariant, GF(stop) is the call of a function GF, or G and F of (stop),
    and FX - n > 0 is a name less n, or F and X of -n > 0. A formula of LTL is not
    translated, so both readings were rejected for one reason; the error now comes
    before the reason. Written apart the formula is rejected as it was."""
    two_readings_at_the_mark(two_spec(invariants=f"i : ALWAYS(stop);\n j : {glued}"))
    assert rejected(two_spec(invariants=f"i : ALWAYS(stop);\n j : {apart}")) == ["LTL formula"]


def test_three_readings_of_one_part_of_the_text():
    """A condition with the calls of two functions; a second term that begins at IF,
    with the call of a function WHENPRESENT in its condition; and one that begins at
    WHEN. Each of them written apart has one reading, rejected for its function."""
    glued = "a MUST_NOT pay WHEN stop OR @IFPRESENT(n) OR WHENPRESENT(n) THEN b2 MUST ship"
    two_readings_at_the_mark(two_spec(glued))
    for apart in ("IF PRESENT(n) OR WHENPRESENT(n)", "IFPRESENT(n) OR WHEN PRESENT(n)"):
        assert rejected(two_spec(glued.replace("@IFPRESENT(n) OR WHENPRESENT(n)", apart))) == ["function call"]
    assert rejected(two_spec(glued.replace("stop OR @IFPRESENT(n) OR WHENPRESENT(n)",
                                           "(stop OR IFPRESENT(n) OR WHENPRESENT(n))"))) == ["function call"]


@pytest.mark.parametrize("before, after", [(b, a) for b in (0, 1, 2, 4) for a in (0, 1, 3)])
def test_two_readings_do_not_depend_on_what_stands_around_the_place(before, after):
    """The same place with up to four other terms before it and three after it, and the
    same for an invariant: the order and the number of the parts chose the reading."""
    others = [f"a MUST_NOT act{k} WHEN n > {k}" for k in range(before + after)]
    two_readings_at_the_mark(two_spec(";\n ".join([*others[:before], GLUED, *others[before:]])))
    apart = two_spec(";\n ".join([*others[:before], GLUED.replace("@IF", "IF "), *others[before:]]))
    assert core(apart).count("(must_not") == before + after + 1
    others = [f"i{k} : ALWAYS(n > {k})" for k in range(before + after + 1)]
    invariants = [*others[:before + 1], "j : @XG(stop)", *others[before + 1:]]
    two_readings_at_the_mark(two_spec(invariants=";\n ".join(invariants)))


@pytest.mark.parametrize("glued, apart", [
    ("IFPRESENT(n) THEN b2 MUST ship", "IF PRESENT(n) THEN b2 MUST ship"),
    ("WHENDEFAULT(n, 1) > 0 THEN b2 MUST ship", "WHEN DEFAULT(n, 1) > 0 THEN b2 MUST ship"),
    ("IF stop THEN a MUST pay ELSEIF PRESENT(n) THEN b2 MUST ship ELSE a MUST b",
     "IF stop THEN a MUST pay ELSE IF PRESENT(n) THEN b2 MUST ship ELSE a MUST b"),
    ("a MUST_NOT pay WHEN stop ORIF PRESENT(n) THEN b2 MUST ship",
     "a MUST_NOT pay WHEN stop OR IF PRESENT(n) THEN b2 MUST ship"),
    # nothing glued: a condition with OR before a THEN
    ("a MUST_NOT pay WHEN stop OR n > 5 THEN b2 MUST ship", "a MUST_NOT pay WHEN (stop OR n > 5) THEN b2 MUST ship"),
])
def test_two_words_of_the_language_glued_together_have_one_reading(glued, apart):
    """Where no name is possible, two glued words of the language are read as they
    were: no condition stands at the beginning of a term, so IFPRESENT(n) is no call
    of a function there."""
    assert "(if " in core(two_spec(glued)) or "(then " in core(two_spec(glued))
    assert reading(two_spec(glued)) == reading(two_spec(apart))


def test_a_type_glued_to_the_next_word_has_one_reading():
    glued = spec(factors="f : BooleanMETADATA, h : HashMETADATA, d : DecimalPOLARITY 1.0")
    assert '(factor "h" (prim string) (none))' in core(glued)
    assert reading(glued) == reading(spec(factors="f : Boolean METADATA, h : Hash METADATA, d : Decimal POLARITY 1.0"))


def test_two_readings_in_the_messages_and_the_exit_codes(tmp_path):
    """The translator without an option, with --actions and with --classify, triel
    actions, triel check and a scenario: the message of a syntax error, with the
    words after the column, and the exit code 1; no report."""
    marked = two_spec(GLUED)
    at = "line %d, column %d: %s" % (*mark_place(marked), TWO_WAYS)
    f, scn = tmp_path / "two.triel", tmp_path / "two.scn"
    f.write_text(marked.replace("@", ""), encoding="utf-8")
    scn.write_text(f'(scenario two (spec "{f.as_posix()}")\n'
                   '  (entry "2026-01-01T00:00:00Z" (activate) (data (stop (bool false)) (n (int 7)))))\n',
                   encoding="utf-8")
    t2c, triel, driver = (str(PARSER / x) for x in ("triel_to_core.py", "triel.py", "triel_eval.py"))
    for args in ([t2c, str(f)], [t2c, "--actions", str(f)], [triel, "actions", str(f)]):
        r = run(args)
        assert (r.returncode, r.stdout, r.stderr) == (1, "", f"{f}: parse error at {at}\n"), args
    r = run([t2c, "--classify", str(f)])
    assert (r.returncode, r.stdout, r.stderr) == (1, f"{f.as_posix()}: PARSE ERROR at {at}\n", "")
    for args in ([triel, "check", str(f), str(scn), "--last"], [driver, str(scn)]):
        r = run(args)
        assert (r.returncode, r.stdout, r.stderr) == (1, "", f"{scn}: the specification does not parse ({at})\n"), args


def test_a_formula_of_ltl_with_two_readings_is_a_syntax_error_not_a_rejection(tmp_path):
    """The exit code is that of a syntax error, 1; written apart it is that of a rejection, 2."""
    marked = two_spec(invariants="i : ALWAYS(stop);\n j : @GF(stop)")
    f = tmp_path / "ltl.triel"
    f.write_text(marked.replace("@", ""), encoding="utf-8")
    r = run([str(PARSER / "triel_to_core.py"), str(f)])
    assert (r.returncode, r.stdout) == (1, "")
    assert r.stderr == "%s: parse error at line %d, column %d: %s\n" % (f, *mark_place(marked), TWO_WAYS)
    f.write_text(marked.replace("@GF", "G F"), encoding="utf-8")
    r = run([str(PARSER / "triel_to_core.py"), str(f)])
    assert r.returncode == 2 and r.stdout.endswith("REJECTED: LTL formula\n") and r.stderr == ""


def test_another_syntax_error_is_not_said_to_have_two_readings(tmp_path):
    """two_readings gives the words for TwoReadings alone: the message of a text that
    does not parse ends at the column, as it did."""
    marked = two_spec("a MUST b @c")
    with pytest.raises(UnexpectedInput) as e:
        translate(marked.replace("@", ""))
    assert not isinstance(e.value, TwoReadings) and two_readings(e.value) == ""
    assert (e.value.line, e.value.column) == mark_place(marked)
    f = tmp_path / "wrong.triel"
    f.write_text(marked.replace("@", ""), encoding="utf-8")
    at = "line %d, column %d" % mark_place(marked)
    r = run([str(PARSER / "triel_to_core.py"), str(f)])
    assert (r.returncode, r.stdout, r.stderr) == (1, "", f"{f}: parse error at {at}\n")
    r = run([str(PARSER / "triel_to_core.py"), "--classify", str(f)])
    assert (r.returncode, r.stdout, r.stderr) == (1, f"{f.as_posix()}: PARSE ERROR at {at}\n", "")


def test_two_readings_are_a_syntax_error_of_the_library_of_a_host():
    """spec_factors reads a specification through parser() too: the same error at the
    same place, a syntax error of lark, with the words of two_readings; written apart
    the specification is read."""
    for marked in (two_spec(GLUED), two_spec(invariants="i : ALWAYS(stop);\n j : @GF(stop)")):
        e = two_readings_at_the_mark(marked, read=triel_host.spec_factors)
        assert isinstance(e, UnexpectedInput) and two_readings(e) == ": " + TWO_WAYS
        assert e.token.line == e.line and e.token.column == e.column and e.pos_in_stream == marked.index("@")
    assert sorted(triel_host.spec_factors(two_spec(GLUED.replace("@IF", "IF ")))) == ["at", "n", "stop"]


# Each place with two readings doubles the number of the trees: 60 places have 2 to
# the power of 60. The forest has each part of the text once, and no tree is made:
# the answer comes in the time of the parse. With ambiguity="explicit", which makes
# every tree, 24 such invariants take more than 6 GB.
LIMITED = ("import runpy, sys\n"
           "try:\n    import resource\n    resource.setrlimit(resource.RLIMIT_AS, (2 << 30,) * 2)\n"
           "except ImportError:\n    pass\n"
           "sys.argv = sys.argv[1:]\nrunpy.run_path(sys.argv[0], run_name='__main__')\n")


def test_sixty_places_with_two_readings_are_found_in_the_time_of_the_parse(tmp_path):
    """In a process with a limit of 120 seconds and, where the system has one, of 2 GB:
    the first of the 60 places, which are of one size."""
    marked = two_spec(invariants=";\n ".join(f"i{k} : " + "@" * (k == 0) + "GF(stop)" for k in range(60)))
    f = tmp_path / "many.triel"
    f.write_text(marked.replace("@", ""), encoding="utf-8")
    r = run(["-c", LIMITED, str(PARSER / "triel_to_core.py"), str(f)], timeout=120)
    assert (r.returncode, r.stdout) == (1, "")
    assert r.stderr == "%s: parse error at line %d, column %d: %s\n" % (f, *mark_place(marked), TWO_WAYS)


@pytest.mark.parametrize("first", [True, False])
def test_two_readings_before_and_after_400_terms(first):
    """The walk through the forest is a loop: a specification of 400 terms is deeper
    than the stack of Python. The place is found at its beginning and at its end,
    and without the place the 400 terms are read."""
    terms = [f"a MUST_NOT pay{k} WHEN n > {k}" for k in range(400)]
    two_readings_at_the_mark(two_spec(";\n ".join([GLUED, *terms] if first else [*terms, GLUED])))
    if first:
        assert core(two_spec(";\n ".join(terms))).count("(must_not") == 400


def test_the_smallest_part_with_two_readings_is_the_place():
    """Of two places the smaller part of the text is named, and of two of one size the first."""
    two_readings_at_the_mark(two_spec(invariants="i : GFPRESENT(n);\n j : @GF(stop);\n k : XX(stop)"))
    two_readings_at_the_mark(two_spec(invariants="i : @XX(stop);\n j : GF(stop);\n k : GFPRESENT(n)"))


# --- two readings on other grammars: the places that the stages before closed ----
#
# The grammar of today has no text with two readings but those above. The tests below
# read with parser() a grammar that has: the terminals from before stage 26p4c, where
# two hyphens were also two minus signs and {- also a bracket and a minus sign; a
# comment that is also a block; a rule with two trees for the same words; a priority.

def grammar_with(monkeypatch, tmp_path, **lines):
    """parser() of the translator on the grammar of today with these lines in place of
    the lines that define the same names; monkeypatch puts the parser of today back."""
    text = (PARSER / "triel.lark").read_text(encoding="utf-8")
    for name, line in lines.items():
        text, n = re.subn(rf"^{name}[ \t]*:.*$", lambda _: line, text, flags=re.M)
        assert n == 1, name
    (tmp_path / "triel.lark").write_text(text, encoding="utf-8")
    monkeypatch.setattr(triel_to_core, "GRAMMAR_PATH", tmp_path / "triel.lark")
    monkeypatch.setattr(triel_to_core, "_parser", None)


BEFORE_26P4C = {"MINUS": "MINUS: /-/", "COMMENT": r"COMMENT: /--[^\n]*/", "ML_COMMENT": r"ML_COMMENT: /\{-.*?-\}/s"}


KEPT = []  # the parser of the grammar with the terminals from before stage 26p4c, made once for the tests below


@pytest.fixture
def before_26p4c(monkeypatch, tmp_path):
    grammar_with(monkeypatch, tmp_path, **BEFORE_26P4C)
    if not KEPT:
        KEPT.append(triel_to_core.parser())
    monkeypatch.setattr(triel_to_core, "_parser", KEPT[0])


@pytest.mark.parametrize("marked", [
    # two hyphens after an amount: a comment, or two minus signs
    comment_spec(handler="PENALTY 1000 @-- n\n, NOTIFY b2"),
    comment_spec(handler="PENALTY 1000 @-- rent\n, NOTIFY b2, NOTIFY a"),
    # {-- before the bracket of TERMS: a comment, or a bracket and a comment to the end of the line
    *[block_spec("@{-- a note --}", order) for order in list(itertools.permutations(BLOCK_TERMS))[::5]],
    # a set that begins with a negative number, above a comment: a set, or a comment up to the next -}
    SETS.replace("{-5, 3}", "@{-5, 3}"), SETS_LINE.replace("{-5, 3}", "@{-5, 3}"),
])
def test_the_places_of_stage_26p4c_have_two_readings_on_the_grammar_before_it(marked, before_26p4c):
    for read in (translate, triel_host.spec_factors):
        two_readings_at_the_mark(marked, read=read)


ONE_KEPT = [comment_spec(handler="PENALTY 1000 @-- n\n CAP 5000"),
            comment_spec(handler="PENALTY 1000 @-- rent\n CAP 5000, NOTIFY b2"),
            comment_spec(term="b2 MUST_NOT ship(5 @-- n\n ) WHEN stop"),
            comment_spec(invariant="ALWAYS(n > 5 @-- n\n)")]


@pytest.mark.parametrize("marked", ONE_KEPT)
def test_a_reading_that_lark_drops_before_there_is_a_forest_is_found(marked, before_26p4c):
    """Two hyphens before CAP, and before the bracket that ends the arguments of an
    action or an invariant, on the grammar from before stage 26p4c: the item that
    waited while the comment was passed over and the item that has read its words are
    equal, and lark keeps one of them. Items keeps both."""
    for read in (translate, triel_host.spec_factors):
        two_readings_at_the_mark(marked, read=read)


@pytest.mark.parametrize("marked", ONE_KEPT)
def test_with_the_set_of_lark_one_of_these_readings_is_taken_and_nothing_is_said(marked, before_26p4c, monkeypatch):
    """Why Items is there: with the OrderedSet of lark in its place the forest has one
    reading of these texts, and OneReading has nothing to find."""
    from lark.utils import OrderedSet
    monkeypatch.setattr(triel_to_core.parser().parser.parser, "Set", OrderedSet)
    assert translate(marked.replace("@", "")).core


def test_the_place_is_the_first_of_all_the_parts_of_one_extent(before_26p4c):
    """Three comments that are also signs and names: several parts with two readings begin and
    end at the same characters, and the place does not depend on which of them is met first."""
    two_readings_at_the_mark(comment_spec(invariant="ALWAYS(n > 5 @-- n\n--n\n--n\n)"))
    two_readings_at_the_mark(comment_spec(handler="PENALTY 1000 @-- n\n -- n\n -- n\n"))


def test_a_comment_that_is_read_as_a_comment_has_one_reading_on_the_grammar_before_26p4c(before_26p4c):
    """Words that are no expression, or after which what follows cannot stand."""
    assert penalty(THOUSAND) in core(comment_spec(handler="PENALTY 1000 -- the rent of a\n, NOTIFY b2"))
    assert penalty(THOUSAND) in core(comment_spec(handler="PENALTY 1000 -- n\n, NOTIFY b2").replace("-- n", "-- n,"))
    assert reading(comment_spec()) and core(SETS.replace("{-5, 3}", "{5, 3}"))


def test_a_comment_at_the_end_of_the_text_that_is_also_a_block_has_two_readings(monkeypatch, tmp_path):
    """A grammar whose comment may begin with MODALITIES: the last block of the text
    is a block or a comment. The text is read to its end in both readings before the
    block is read, and lark does not add the second: Items finds it by in."""
    grammar_with(monkeypatch, tmp_path, COMMENT=r"COMMENT: /(?<!\{)--[^\n]*|MODALITIES[^\n]*/")
    for end in ("@MODALITIES { m : { k : 1 } }\n", "@MODALITIES { m : { k : 1 } } -- a note\n {- and one more -}\n"):
        for read in (translate, triel_host.spec_factors):
            two_readings_at_the_mark(two_spec() + end, read=read)
    assert core(two_spec()) and core(two_spec() + "-- MODALITIES { m : { k : 1 } }\n")


def test_two_trees_of_the_same_words_are_two_readings(monkeypatch, tmp_path):
    """A rule by which a AND b AND c is (a AND b) AND c or a AND (b AND c): the words
    are the same and the trees differ. The place is the first word of the smallest
    part of the text that has two trees, and of two parts of one size the first."""
    grammar_with(monkeypatch, tmp_path,
                 conjunction_expr='conjunction_expr: negation_expr | conjunction_expr "AND" conjunction_expr')
    for condition in ("@stop AND PRESENT(n) AND PRESENT(at)",
                      # five conditions: the smallest three of them that stand side by side
                      "PRESENT(n) AND n > 100 AND @stop AND n < 5 AND stop",
                      # two parts of one size, the second among four conditions
                      "@stop AND n < 5 AND stop OR n > 100 AND stop AND n < 5 AND stop",
                      # two conditions have one tree
                      "n > 100 OR at == at AND n < 5000 OR @stop AND n < 5 AND stop"):
        for read in (translate, triel_host.spec_factors):
            two_readings_at_the_mark(two_spec(f"a MUST_NOT pay WHEN {condition}"), read=read)
    assert triel_to_core.parser().parse(two_spec("a MUST_NOT pay WHEN stop AND PRESENT(n)"))


@pytest.mark.parametrize("name, line", [
    ("COMMENT", r"COMMENT.2: /(?<!\{)--[^\n]*/"),
    ("NOT_KEYWORD", r"NOT_KEYWORD.1: /\bNOT\b/"),
    ("term_ref", 'term_ref.2: "REF" identifier'),
])
def test_a_priority_in_the_grammar_is_refused(name, line, monkeypatch, tmp_path):
    """A priority of a terminal or of a rule would choose between two readings and hide
    that there are two: no parser is made, at the first call and at every later one."""
    grammar_with(monkeypatch, tmp_path, **{name: line})
    for read in (translate, triel_host.spec_factors):
        with pytest.raises(RuntimeError, match="priority"):
            read(two_spec())
    assert triel_to_core._parser is None


@pytest.mark.parametrize("change", ["no Set", "the set of Python", "no forest_sum_visitor"])
def test_a_lark_whose_earley_parser_is_another_is_refused(change, monkeypatch):
    """Set and forest_sum_visitor are attributes of the Earley parser of lark 1.3.1 and
    of no interface of it. With a lark that does not read them they would be set for
    nothing, and two readings would pass in silence: no parser is made."""
    import lark.parsers.earley
    made = lark.parsers.earley.Parser.__init__

    def another(self, *args, **options):
        made(self, *args, **options)
        if change == "no Set":
            del self.Set
        elif change == "the set of Python":
            self.Set = set
        else:
            del self.forest_sum_visitor

    monkeypatch.setattr(lark.parsers.earley.Parser, "__init__", another)
    monkeypatch.setattr(triel_to_core, "_parser", None)
    for read in (translate, triel_host.spec_factors):
        with pytest.raises(RuntimeError, match="lark") as e:
            read(two_spec())
        assert "priority" not in str(e.value)
    assert triel_to_core._parser is None


def test_parser_puts_its_classes_into_the_earley_parser_of_lark_once():
    earley = triel_to_core.parser().parser.parser
    assert earley.forest_sum_visitor is OneReading and earley.Set is Items
    assert triel_to_core.parser() is triel_to_core.parser() and earley is triel_to_core.parser().parser.parser


def test_items_keeps_both_of_two_equal_items_with_different_nodes():
    """Items as the Earley parser of lark uses it: made empty or of items, add, in, a
    loop and its truth value. Two equal items with one node are one item, as in the
    set of lark; with different nodes they become a new item, whose node has the two
    nodes as its readings, and the items and the nodes that were there are as they were."""
    from lark.parsers.earley_common import Item
    from lark.parsers.earley_forest import StableSymbolNode
    rule = triel_to_core.parser().rules[0]

    def item(end, start=0):
        x = Item(rule, 1, start)
        x.node = StableSymbolNode(x.s, start, end)
        return x

    def nodes(x):
        return [(r.left, r.right) for r in x.node.children]

    a, b, c, other = item(5), item(9), item(7), item(5, start=2)
    same = Item(rule, 1, 0)
    same.node = a.node
    items = Items()
    assert not items and len(items) == 0 and list(items) == [] and a not in items
    items.add(a)
    items.add(other)
    items.add(same)
    assert items and len(items) == 2 and a in items and same in items and other in items
    assert item(5, start=3) not in items
    assert [x is y for x, y in zip(items, [a, other])] == [True, True]
    copy = Items(items)
    items.add(b)
    joined = list(items)[0]
    assert len(items) == 2 and list(items)[1] is other and joined is not a and joined is not b and joined == a
    assert nodes(joined) == [(a.node, None), (b.node, None)] and (joined.node.start, joined.node.end) == (0, 9)
    assert joined.node is not a.node and nodes(a) == nodes(b) == []
    assert [x is y for x, y in zip(copy, [a, other])] == [True, True]
    # an item that is there again, by add and by in, changes nothing; a third node is a third reading
    items.add(b)
    items.add(same)
    assert a in items and b in items and list(items)[0] is joined
    assert c in items and len(items) == 2
    three = list(items)[0]
    assert three is not joined and nodes(three) == [(a.node, None), (b.node, None), (c.node, None)]
    assert nodes(joined) == [(a.node, None), (b.node, None)]
    # in joins too, since lark does not add an item that is there
    column = Items([a, other])
    assert b in column and nodes(list(column)[0]) == [(a.node, None), (b.node, None)] and list(column)[1] is other
    assert OneReading().visit(a.node) is None


def test_two_readings_of_a_part_without_a_word_are_an_error_with_a_place():
    """No text of the grammar gives a part with two readings and no word in it, so the
    forest is made here, of nodes of lark. OneReading raises TwoReadings for it and
    nothing else: its place is the first word after the beginning of the part, the last
    word of the text when none follows, and line 1, column 1 in a text without a word."""
    from lark import Token
    from lark.parsers.earley_common import Item
    from lark.parsers.earley_forest import StableSymbolNode, TokenNode
    rule = triel_to_core.parser().rules[0]

    def item(start, end):
        x = Item(rule, 1, start)
        x.node = StableSymbolNode(x.s, start, end)
        return x

    def one(end, left, right):
        node = StableSymbolNode(rule.origin, 0, end)
        node.add_family(rule.origin, rule, 0, left, right)
        return node

    def word(text, at):
        return TokenNode(Token("NAME", text, at, 1, at + 1), None)

    def place(root):
        with pytest.raises(TwoReadings) as e:
            OneReading().visit(root)
        assert str(e.value) == f"line {e.value.line}, column {e.value.column}: the text can be read in two ways"
        return e.value.token

    column = Items([item(8, 8)])
    assert item(8, 9) in column
    part = list(column)[0].node  # two readings of the characters 8 to 9, and no word in either
    assert len(part.children) == 2 and (part.start, part.end) == (8, 9)
    nothing = place(part)
    assert (nothing.type, nothing.line, nothing.column) == ("$END", 1, 1)
    before = one(9, one(6, None, word("before", 0)), part)
    assert OneReading().visit(before.children[0].left) is None
    last = place(before)
    assert (last, last.column) == ("before", 1)
    after = place(one(20, one(15, before, word("next", 10)), word("last", 16)))
    assert (after, after.column) == ("next", 11)


# 1,500 in a list of values is 1500 for a person, and 1 and 500 for the grammar: a syntax
# error. The grammar has three places where a number can stand on both sides of a comma:
# the arguments of an action, an event or a function, the ends of a RANGE, and a SET.
def comma_specs(numbers):
    zk = 'level : ZK<Integer> PROVES(self IN {}) METADATA, f : Boolean METADATA, n : Integer METADATA'
    decl = 'PROOF_SYSTEM: PLONK CURVE: "bn254"'
    factors = "f : Boolean METADATA, n : Integer METADATA"
    return {
        "an action": spec(terms=f"a MUST_NOT pay({numbers})", factors=factors),
        "an action after ON": spec(terms=f"ON pay({numbers}) DO b2 MUST ship", factors=factors),
        "an event of a derived factor": spec(factors=factors).replace(
            "INVARIANTS", f"DERIVED {{ c := COUNT ON a pay({numbers}) WITHIN 1 DAY }}\nINVARIANTS"),
        "a function": spec(terms=f"a MUST_NOT pay WHEN max({numbers}) > n", factors=factors),
        "a set": spec(decl=decl, factors=zk.format(f"SET {{{numbers}}}")),
        "a range": spec(decl=decl, factors=zk.format(f"RANGE [{numbers}]")),
    }


def says(src, text, one):
    """The text is no specification, because of its numbers text, which can also be one."""
    with pytest.raises(TwoReadings) as e:
        translate(src)
    assert src.splitlines()[e.value.line - 1][e.value.column - 1:].startswith(text)
    return str(e.value) == (f"line {e.value.line}, column {e.value.column}: {text} can be read in two ways: "
                            f"write {one}, or a space after the comma")


@pytest.mark.parametrize("place", comma_specs(""))
def test_a_comma_in_a_number_is_a_syntax_error_in_every_place(place):
    assert says(comma_specs("1,500")[place], "1,500", "1500")
    assert isinstance(translate(comma_specs("1, 500")[place]), triel_to_core.Translation)


@pytest.mark.parametrize("numbers, text, one", [
    ("7, 1,500", "1,500", "1500"), ("-1,500", "1,500", "1500"), ("1,500.5", "1,500.5", "1500.5"),
    ("1,000,000", "1,000,000", "1000000"), ("1,500, 7", "1,500", "1500"), ("1,500,20", "1,500", "1500"),
    ("1,500.5,100", "1,500.5", "1500.5"), ("100,200", "100,200", "100200"), ("1000,500", "1000,500", "1000500"),
    ("10,500", "10,500", "10500"), ("7, 50,000", "50,000", "50000"), ("7 ,50,000", "50,000", "50000"),
    ("7,{- c -}50,000", "50,000", "50000"), ("0, 1,500", "1,500", "1500"),
])
def test_a_comma_in_a_number_is_a_syntax_error(numbers, text, one):
    for place in ("an action", "a set"):
        assert says(comma_specs(numbers)[place], text, one), place


@pytest.mark.parametrize("numbers, text", [("0,500", "0,500"), ("0,050", "0,050"), ("-0,500", "0,500"), ("0,500,000", "0,500,000"),
                                           ("0,100.5", "0,100.5"), ("1,50,000", "50,000"), ("7,1,500", "1,500"),
                                           ("0.5,1,500", "1,500"), ("1,5000,000", "5000,000"), ("7, 1,50,000", "50,000")])
def test_the_message_of_a_comma_names_no_number_that_is_none_or_part_of_one(numbers, text):
    """0,500 is not 0500, and 1,50000 is two values without an error."""
    for place in ("an action", "a set"):
        assert says(comma_specs(numbers)[place], text, "the number without commas"), place


def test_a_name_before_the_comma_is_no_part_of_the_number():
    assert says(spec(terms="a MUST_NOT pay(n,1,500)", factors="f : Boolean METADATA, n : Integer METADATA"), "1,500", "1500")


@pytest.mark.parametrize("numbers", ["1, 500", "1,\n500", "1 ,500", "1,{- c -}500", "1,50", "1,5000", "1,5", "0.5,100", "1,-500",
                                     "1,50.123"])
def test_a_comma_between_two_numbers_is_none(numbers):
    def outcome(src):
        tr = translate(src)
        return sexp(tr.core) if not tr.rejected else sorted(tr.rejected)

    apart = re.sub(r"\{-.*?-\}|\s", "", numbers).replace(",", ", ")
    for place in ("an action", "a set"):
        assert outcome(comma_specs(numbers)[place]) == outcome(comma_specs(apart)[place]), place


@pytest.mark.parametrize("terms", ["a MUST_NOT pay(1,500);\n " + GLUED, GLUED + ";\n a MUST_NOT pay(1,500)"])
def test_two_readings_are_named_before_a_comma_in_a_number(terms):
    """A text with both errors has the message of two readings, wherever the number stands."""
    two_readings_at_the_mark(two_spec(terms))


def test_a_comma_in_a_string_or_in_a_comment_is_none():
    assert core(spec(terms='a MUST_NOT pay("1,500") -- 1,500\n {- of 1,500 -}'))
    assert core(spec(terms="a MUST_NOT pay(n1,500)", factors="f : Boolean METADATA, n1 : Integer METADATA"))


@pytest.mark.parametrize("terms, at", [("a MUST_NOT pay WHEN n > 1,500", ",500"), ("a MUST pay WITHIN 1,500 DAYS", ",500"),
                                       ("a MUST pay WITHIN 5 DAYS; a ON_BREACH PENALTY 9 CAP 1,500", "500")])
def test_a_comma_in_a_number_that_was_an_error_before_is_the_same_error(terms, at):
    src = spec(terms=terms, factors="f : Boolean METADATA, n : Integer METADATA")
    with pytest.raises(UnexpectedInput) as e:
        translate(src)
    assert not isinstance(e.value, TwoReadings)
    assert e.value.line == 3 and src.splitlines()[2][e.value.column - 1:].startswith(at)


def test_a_comma_in_a_number_is_a_syntax_error_for_every_program(tmp_path):
    from triel_host import spec_factors
    src = spec(terms="a MUST_NOT pay(1,500)")
    words = (f"line 3, column {src.splitlines()[2].index('1,500') + 1}: 1,500 can be read in two ways: "
             "write 1500, or a space after the comma")
    f = tmp_path / "comma.triel"
    f.write_text(src, encoding="utf-8")
    (tmp_path / "comma.scn").write_text(f'(scenario t (spec "{f.as_posix()}") '
                                        '(entry "2026-01-01T00:00:00Z" (activate) (data (f (bool true)))))\n', encoding="utf-8")
    assert classify([f]) == ([f"{f.as_posix()}: PARSE ERROR at {words}"], False)
    for command, said in ((["triel_to_core.py", str(f)], f"{f}: parse error at {words}\n"),
                          (["triel_to_core.py", "--actions", str(f)], f"{f}: parse error at {words}\n"),
                          (["triel.py", "check", "comma.triel", "comma.scn"], f"the specification does not parse ({words})\n"),
                          (["triel_eval.py", "comma.scn"], f"the specification does not parse ({words})\n")):
        r = subprocess.run([sys.executable, str(PARSER / command[0]), *command[1:]], cwd=tmp_path, capture_output=True,
                           text=True, encoding="utf-8")
        assert (r.returncode, r.stdout) == (1, "") and r.stderr.endswith(said), r
    with pytest.raises(UnexpectedInput) as e:
        spec_factors(src)
    assert str(e.value) == words


# Six cases of the terminals of section 12 of triel.lark that the tests of the names
# above do not hold: a keyword and a digit are a name; NOT glued to PRESENT is a name,
# so NOTPRESENT(n) is the call of a function; a truth value is written in small
# letters only; and a digit of another script is no digit.
@pytest.mark.parametrize("name, type_, cond, expected", [
    ("IF0", "Boolean", "IF0", "<IF0>"),
    ("IF0", "Integer", "IF0 == 1", '(eq (name (path "IF0")) (const (int 1)))'),
    ("TRUE", "Boolean", "TRUE", "<TRUE>"),
    ("True", "Boolean", "True", "<True>"),
    ("TRUE", "Integer", "TRUE == 1", '(eq (name (path "TRUE")) (const (int 1)))'),
])
def test_a_keyword_with_a_digit_and_a_truth_value_in_capitals_are_names(name, type_, cond, expected):
    c = core(keyword_spec(f"a MUST_NOT pay WHEN {cond}", names={name: type_}))
    assert f'(factor "{name}" (prim {"int" if type_ == "Integer" else "bool"}) (none))' in c
    assert with_conditions(f'(must_not "a" "pay" {expected})') in c


def test_if_glued_to_a_digit_begins_no_conditional_term():
    """IF0 == 1 THEN ... is no term, since IF0 is a name; IF 0 == 1 THEN ... is one."""
    with pytest.raises(UnexpectedInput):
        translate(keyword_spec("IF0 == 1 THEN b2 MUST ship", names={"IF0": "Integer"}))
    assert '(if (eq (const (int 0)) (const (int 1))) (must "b2" "ship" (none) (none)) (skip))' in core(
        keyword_spec("IF 0 == 1 THEN b2 MUST ship", names={"IF0": "Integer"}))


def test_not_glued_to_present_is_the_name_of_a_function():
    assert rejected(keyword_spec(invariants="i : ALWAYS(NOTPRESENT(n))")) == ["function call"]
    assert '(always (not (present (path "n"))))' in core(keyword_spec(invariants="i : ALWAYS(NOT PRESENT(n))"))


@pytest.mark.parametrize("number", ["@", "1@", "@1", "1.@", "@.5", "1.5@"])
def test_a_digit_of_another_script_is_no_digit(number):
    """ARABIC-INDIC DIGIT THREE, DEVANAGARI DIGIT ONE and FULLWIDTH DIGIT FIVE, in an
    integer and in a decimal: a syntax error, never the number that int() reads."""
    for digit in (0x0663, 0x0967, 0xFF15):
        assert unicodedata.digit(chr(digit)) in (1, 3, 5) and chr(digit).isprintable()
        with pytest.raises(UnexpectedInput):
            translate(keyword_spec(f"a MUST_NOT pay WHEN n > {number.replace('@', chr(digit))}"))
    assert core(keyword_spec(f"a MUST_NOT pay WHEN n > {number.replace('@', '3')}"))


def test_decimal_literal_is_exact():
    c = core(spec(invariants="i : ALWAYS(g >= 12.50)", factors="g : Decimal METADATA"))
    assert '(factor "g" (prim decimal) (none))' in c
    assert '(always (le (const (dec 1250 2)) (name (path "g"))))' in c


@pytest.mark.parametrize("cond, expected", [
    ("g < 1", '(lt (name (path "g")) (const (int 1)))'),
    ("g <= 1", '(le (name (path "g")) (const (int 1)))'),
    ("g > 1", '(lt (const (int 1)) (name (path "g")))'),
    ("g >= 1", '(le (const (int 1)) (name (path "g")))'),
    ("g > -0.5", '(lt (const (dec -5 1)) (name (path "g")))'),
    ("g == 2500.00", '(eq (name (path "g")) (const (dec 250000 2)))'),
])
def test_ordering_comparisons(cond, expected):
    c = core(spec(invariants=f"i : ALWAYS({cond})", factors="g : Decimal METADATA"))
    assert f"(always {expected})" in c


@pytest.mark.parametrize("factors, cond", [
    ('g : String METADATA', 'g < "x"'),
    ('g : Boolean METADATA', 'g <= true'),
    ('g : DateTime METADATA', 'g > DATETIME("2026-01-01T00:00:00Z")'),
])
def test_ordering_comparison_of_a_non_number_is_rejected(factors, cond):
    assert rejected(spec(invariants=f"i : ALWAYS({cond})", factors=factors)) == \
        ["ordering comparison of a non-number"]


def test_integer_and_decimal_factors_compare():
    c = core(spec(invariants="i : ALWAYS(n <= g)", factors="n : Integer METADATA, g : Decimal METADATA"))
    assert '(always (le (name (path "n")) (name (path "g"))))' in c


# --- == and != compare values of one type ----------------------------------

EQ_FACTORS = ("g : Integer METADATA, d : Decimal METADATA, s : String METADATA, "
              "f : Boolean METADATA, t : DateTime METADATA, u : DateTime METADATA, "
              "h : Hash METADATA, ad : Address METADATA, "
              "og : Optional<Integer> METADATA, os : Optional<String> METADATA, "
              "r : Record { x : Integer, q : Record { w : DateTime } } METADATA")
JAN1 = 'DATETIME("2026-01-01T00:00:00Z")'


@pytest.mark.parametrize("cond, why", [
    ('g == "5"', "comparison of different types"),
    ("f == 1", "comparison of different types"),
    ("s == g", "comparison of different types"),
    ('t == "2026-01-01T00:00:00Z"', "comparison of different types"),
    ('g != "5"', "comparison of different types"),
    ("t == 5", "comparison of different types"),
    ("t == g", "comparison of different types"),
    (f"{JAN1} == 1767225600", "comparison of different types"),
    ('"5" == g', "comparison of different types"),
    ("1 == f", "comparison of different types"),
    ('1 == "1"', "comparison of different types"),
    ("true == 1", "comparison of different types"),
    ("s == -5", "comparison of different types"),
    ("f == -1", "comparison of different types"),
    ('r.x == "5"', "comparison of different types"),
    ('DEFAULT(og, 0) == DEFAULT(os, "x")', "comparison of different types"),
    ('og == "5"', "comparison of different types"),
    # The fallback is rejected first; the comparison is not checked.
    ('DEFAULT(og, "x") == 0', "DEFAULT fallback of another type"),
])
def test_comparison_of_different_types_is_rejected(cond, why):
    assert rejected(spec(invariants=f"i : ALWAYS({cond})", factors=EQ_FACTORS)) == [why]


@pytest.mark.parametrize("cond, expected", [
    ("g == 5", '(eq (name (path "g")) (const (int 5)))'),
    ("g == -5", '(eq (name (path "g")) (const (int -5)))'),
    ("g == d", '(eq (name (path "g")) (name (path "d")))'),
    ("g == 2.5", '(eq (name (path "g")) (const (dec 25 1)))'),
    ("d == 2.5", '(eq (name (path "d")) (const (dec 25 1)))'),
    ("5 == g", '(eq (const (int 5)) (name (path "g")))'),
    ("5 == 5.0", '(eq (const (int 5)) (const (dec 50 1)))'),
    ('s == "x"', '(eq (name (path "s")) (const (str "x")))'),
    ('"x" != s', '(not (eq (const (str "x")) (name (path "s"))))'),
    ("h == ad", '(eq (name (path "h")) (name (path "ad")))'),
    ('h == "abc"', '(eq (name (path "h")) (const (str "abc")))'),
    ("s == h", '(eq (name (path "s")) (name (path "h")))'),
    (f"t == {JAN1}", '(eq (name (path "t")) (const (time 1767225600)))'),
    ("t == u", '(eq (name (path "t")) (name (path "u")))'),
    ("f == true", '(eq (name (path "f")) (const (bool true)))'),
    ("f != false", '(not (eq (name (path "f")) (const (bool false))))'),
    ("r.x == 5", '(eq (name (path "r" "x")) (const (int 5)))'),
    ("r.q.w == t", '(eq (name (path "r" "q" "w")) (name (path "t")))'),
    ("og == 5", '(eq (name (path "og")) (const (int 5)))'),
    ('os == "x"', '(eq (name (path "os")) (const (str "x")))'),
    ("DEFAULT(og, 0) == 2.5", '(eq (default (path "og") (const (int 0))) (const (dec 25 1)))'),
])
def test_comparison_of_one_type(cond, expected):
    c = core(spec(invariants=f"i : ALWAYS({cond})", factors=EQ_FACTORS))
    assert f"(always {expected})" in c


@pytest.mark.parametrize("terms, invariants", [
    ("a MUST b", "i : ALWAYS({c})"),
    ("a MUST_NOT b WHEN {c}", "i : ALWAYS(f)"),
    ("IF {c} THEN a MUST b", "i : ALWAYS(f)"),
    ("a MUST b UNLESS {c} DO a MUST e", "i : ALWAYS(f)"),
    ("a MUST b", "i : ALWAYS(NOT {c})"),
], ids=["ALWAYS", "MUST_NOT WHEN", "IF", "UNLESS", "NOT"])
@pytest.mark.parametrize("c, why", [
    ('g == "5"', ["comparison of different types"]),
    ('t != "2026-01-01T00:00:00Z"', ["comparison of different types"]),
    ("g == 5", []),
    (f"t != {JAN1}", []),
])
def test_comparison_rule_in_every_context(terms, invariants, c, why):
    src = spec(terms=terms.format(c=c), invariants=invariants.format(c=c), factors=EQ_FACTORS)
    assert rejected(src) == why


@pytest.mark.parametrize("factors, cond", [
    ("x : Duration METADATA", 'x == "5"'),
    ("x : Duration METADATA", "x == 5"),
    ("r : Record { x : Duration } METADATA", 'r.x == "5"'),
])
def test_comparison_with_a_rejected_type_is_not_checked(factors, cond):
    assert rejected(spec(invariants=f"i : ALWAYS({cond})", factors=factors)) == ["type Duration"]


@pytest.mark.parametrize("src", [
    spec(factors="f : Float METADATA"),
    spec(invariants="i : ALWAYS(g >= 1.5e3)", factors="g : Decimal METADATA"),
])
def test_float_and_exponents_do_not_parse(src):
    with pytest.raises(UnexpectedInput):
        translate(src)


def test_datetime_is_seconds_since_the_epoch():
    c = core(spec(terms='a MUST b BY DATETIME("1970-01-02T00:00:00Z")'))
    assert '(must "a" "b" (at 86400) (none))' in c


@pytest.mark.parametrize("text", ["2026-13-01T00:00:00Z", "2026-01-01T00:00:00+01:00",
                                  "2026-01-01"])
def test_datetime_must_be_iso_utc(text):
    assert rejected(spec(terms=f'a MUST b BY DATETIME("{text}")')) == ["DATETIME not ISO-8601 UTC"]


@pytest.mark.parametrize("unit", ["BUSINESS_DAYS", "MONTHS", "YEARS"])
def test_calendar_units_are_rejected(unit):
    assert rejected(spec(terms=f"a MUST b WITHIN 2 {unit}")) == ["calendar unit"]


def test_durations_are_seconds():
    c = core(spec(terms="a MUST b WITHIN 2 HOURS; a ON_BREACH CURE_BY 30 MINUTES"))
    assert '(after 7200)' in c and '(cure_by 1800)' in c


CUR = 'CURRENCY: "EUR"'


def test_penalty_literal():
    c = core(spec(terms='a MUST b WITHIN 1 DAYS; a ON_BREACH PENALTY 500, NOTIFY b2', decl=CUR))
    assert '(on_breach "a" (penalty (val (const (int 500))) (none)) (notify "b2"))' in c


CONT = "§2.6 defines continuations only for obligations"


@pytest.mark.parametrize("act", ["TERMINATE", "CURE_BY 1 DAYS", "ESCALATE_TO b2"])
def test_continuation_bound_to_a_prohibition_is_rejected(act):
    assert rejected(spec(terms=f"a MUST_NOT b; a ON_BREACH NOTIFY b2, {act}")) == [CONT]
    assert rejected(spec(terms=f"(a MUST_NOT b); a ON_BREACH {act}")) == [CONT]


def test_decimal_penalty_is_exact():
    c = core(spec(terms="a MUST b WITHIN 1 DAYS; a ON_BREACH PENALTY 250.50", decl=CUR))
    assert '(penalty (val (const (dec 25050 2))) (none))' in c


def test_informational_actions_bound_to_a_prohibition():
    c = core(spec(terms="a MUST_NOT b; a ON_BREACH NOTIFY b2, PENALTY 5", decl=CUR))
    assert '(on_breach "a" (notify "b2") (penalty (val (const (int 5))) (none)))' in c


@pytest.mark.parametrize("terms", [
    "a MUST_NOT b; a MUST c WITHIN 1 DAYS; a ON_BREACH TERMINATE",
    "a MUST c WITHIN 1 DAYS; b2 MUST_NOT b; a ON_BREACH TERMINATE",
    "a MUST c WITHIN 1 DAYS; a MAY d; a ON_BREACH TERMINATE",
    "a MUST c WITHIN 1 DAYS; a MUST_NOT b THEN a MUST d; a ON_BREACH TERMINATE",
])
def test_continuation_binds_to_the_nearest_obligation(terms):
    assert not translate(spec(terms=terms)).rejected


def test_continuation_after_the_nearest_prohibition_is_rejected():
    assert rejected(spec(terms="a MUST c WITHIN 1 DAYS; a MUST_NOT b; a ON_BREACH CURE_BY 1 DAYS"))         == [CONT]


N = "g : Decimal METADATA, h : Optional<Integer> METADATA, f : Boolean METADATA"


@pytest.mark.parametrize("amount, expected", [
    ("g * 0.05 CAP 10000",
     '(penalty (mul (val (name (path "g"))) (val (const (dec 5 2)))) (int 10000))'),
    ("g - 5 + 2 * 3",
     '(penalty (add (sub (val (name (path "g"))) (val (const (int 5)))) '
     '(mul (val (const (int 2))) (val (const (int 3))))) (none))'),
    ("-(g + 1) CAP 2.5",
     '(penalty (neg (add (val (name (path "g"))) (val (const (int 1))))) (dec 25 1))'),
    ("DEFAULT(h, 0) * 2",
     '(penalty (mul (val (default (path "h") (const (int 0)))) (val (const (int 2)))) (none))'),
])
def test_penalty_amount(amount, expected):
    c = core(spec(terms=f"a MUST b WITHIN 1 DAYS; a ON_BREACH PENALTY {amount}", factors=N,
                  decl=CUR))
    assert expected in c


@pytest.mark.parametrize("amount, why", [
    ("g / 2", "division in PENALTY"),
    ("g % 2", "division in PENALTY"),
    ('"x"', "PENALTY of a non-number"),
    ("f", "PENALTY of a non-number"),
    ("g > 1", "PENALTY of a non-number"),
    ("PRESENT(g)", "PENALTY of a non-number"),
    ('g CAP "x"', "CAP (not a number)"),
    ("k * 2", "undeclared factor"),
])
def test_penalty_rejections(amount, why):
    assert rejected(spec(terms=f"a MUST b WITHIN 1 DAYS; a ON_BREACH PENALTY {amount}",
                         factors=N, decl=CUR)) == [why]


def oracle_spec(decl, factors="f : Boolean METADATA SOURCE o"):
    return (f"SPECIFICATION t VERSION 1.0.0 {decl}\n"
            "SUBJECTS { a : PARTY, o : ORACLE }\n"
            f"TERMS {{ a MUST b }}\nFACTORS {{ {factors} }}\nINVARIANTS {{ i : ALWAYS(f) }}\n")


@pytest.mark.parametrize("decl, factors, why", [
    ("", "f : Boolean METADATA SOURCE o", ["ORACLE source without PROVENANCE_REQUIRED"]),
    ("PROVENANCE_REQUIRED: false", "f : Boolean METADATA SOURCE o",
     ["ORACLE source without PROVENANCE_REQUIRED"]),
    ("", "f : Boolean POLARITY 1.0 SOURCE o", ["ORACLE source without PROVENANCE_REQUIRED"]),
    ("PROVENANCE_REQUIRED: true", "f : Boolean METADATA SOURCE o", []),
    ("", "f : Boolean METADATA SOURCE a", []),
    ("", "f : Boolean METADATA", []),
])
def test_oracle_source_requires_provenance(decl, factors, why):
    assert rejected(oracle_spec(decl, factors)) == why


@pytest.mark.parametrize("terms", [
    "a MUST b WITHIN 1 DAYS; a ON_BREACH PENALTY 500",
    "a MUST_NOT b; a ON_BREACH NOTIFY b2, PENALTY 5",
])
def test_penalty_requires_currency(terms):
    assert rejected(spec(terms=terms)) == ["PENALTY without CURRENCY"]
    assert rejected(spec(terms=terms, decl='JURISDICTION "EU"')) == ["PENALTY without CURRENCY"]
    assert not translate(spec(terms=terms, decl=CUR)).rejected
    assert not translate(spec(terms="a MUST b WITHIN 1 DAYS; a ON_BREACH NOTIFY b2")).rejected


# --- action arguments and FROM ------------------------------------------------

@pytest.mark.parametrize("act, expected", [
    ("pay(b2, 100)", '(action "pay" (path "b2") (int 100))'),
    ("pay(b2, 100.50, -1)", '(action "pay" (path "b2") (dec 10050 2) (int -1))'),
    ('note("x", true)', '(action "note" (str "x") (bool true))'),
    ("submit(g)", '(action "submit" (path "g"))'),
    ("submit(r.x)", '(action "submit" (path "r" "x"))'),
    ("pay()", '(action "pay")'),
])
def test_action_arguments(act, expected):
    c = core(spec(terms=f"a MUST {act}", factors="f : Boolean METADATA, g : Integer METADATA, r : Record { x : Integer } METADATA"))
    assert f'(must "a" {expected} (none) (none))' in c


@pytest.mark.parametrize("act, why", [
    ("pay(c)", "action argument (undeclared name)"),
    ("pay(g + 1)", "action argument (not a name or literal)"),
    ("pay(g > 1)", "action argument (not a name or literal)"),
    ("pay(DEFAULT(g, 1))", "action argument (not a name or literal)"),
    ("pay(r.y)", "undeclared field"),
])
def test_action_argument_rejections(act, why):
    assert rejected(spec(terms=f"a MUST {act}",
                         factors="f : Boolean METADATA, g : Integer METADATA, r : Record { x : Integer } METADATA")) == [why]


def test_arguments_in_permissions_and_prohibitions():
    c = core(spec(terms="a MAY pay(b2) WHEN f; a MUST_NOT pay(b2, 1)"))
    assert '(may "a" (action "pay" (path "b2")) (eq (name (path "f")) (const (bool true))))' in c
    assert '(must_not "a" (action "pay" (path "b2") (int 1)) (true))' in c


@pytest.mark.parametrize("terms, expected", [
    ('a MUST b BY 10 DAYS FROM DATETIME("2026-03-01T00:00:00Z")',
     '(must "a" "b" (after 864000) (at 1772323200))'),
    ('a MUST b FROM DATETIME("2026-03-01T00:00:00Z")', '(must "a" "b" (none) (at 1772323200))'),
    ("a MUST b BY t FROM s", '(must "a" "b" (factor (path "t") 0) (factor (path "s") 0))'),
    ("a MUST b FROM s WITHIN 1 DAYS", '(must "a" "b" (after 86400) (factor (path "s") 0))'),
])
def test_from(terms, expected):
    c = core(spec(terms=terms, factors="f : Boolean METADATA, s : DateTime METADATA, t : DateTime METADATA"))
    assert f"(terms {expected})" in c


@pytest.mark.parametrize("terms, why", [
    ('a MAY c THEN a MUST b FROM DATETIME("2026-03-01T00:00:00Z")', "FROM in a composite term"),
    ('d := a MUST b FROM DATETIME("2026-03-01T00:00:00Z"); a MAY c THEN REF d',
     "REF to a term with FROM"),
    ("a MUST b FROM u", "undeclared factor"),
])
def test_from_rejections(terms, why):
    assert rejected(spec(terms=terms)) == [why]


def test_until_is_a_syntax_error():
    with pytest.raises(UnexpectedInput):
        translate(spec(terms='a MUST b FROM DATETIME("2026-03-01T00:00:00Z") UNTIL DATETIME("2026-04-01T00:00:00Z")'))


@pytest.mark.parametrize("terms, expected", [
    ("a MUST b WITHIN 2 DAYS ELSE b2 MUST c BY 1 DAYS",
     '(must_else "a" "b" (after 172800) "b2" "c" (after 86400))'),
    ('a MUST b WITHIN 2 DAYS ELSE a MUST c BY DATETIME("2026-03-20T00:00:00Z")',
     '(must_else "a" "b" (after 172800) "a" "c" (at 1773964800))'),
    ("a MUST b WITHIN 2 DAYS ELSE a MUST c", '(must_else "a" "b" (after 172800) "a" "c" (none))'),
    ('a MUST b WITHIN DATETIME("2026-03-20T00:00:00Z") ELSE a MUST c BY DATETIME("2026-03-20T00:00:01Z")',
     '(must_else "a" "b" (at 1773964800) "a" "c" (at 1773964801))'),
])
def test_within_else(terms, expected):
    assert f"(terms {expected})" in core(spec(terms=terms))


@pytest.mark.parametrize("terms, why", [
    ("a MAY c THEN a MUST b WITHIN 2 DAYS ELSE a MUST c", "WITHIN ... ELSE in a composite term"),
    ("a MUST b WITHIN 2 DAYS ELSE a MAY c", "ELSE (non-obligation)"),
    ('a MUST b WITHIN 2 DAYS ELSE a MUST c FROM DATETIME("2026-03-01T00:00:00Z")', "FROM in ELSE"),
    ('a MUST b FROM DATETIME("2026-03-01T00:00:00Z") WITHIN 2 DAYS ELSE a MUST c', "FROM with ELSE"),
    ("a MAY b WITHIN 2 DAYS ELSE a MUST c", "WITHIN (non-obligation)"),
    ("a MUST b WITHIN 2 DAYS ELSE a MUST c; a ON_BREACH NOTIFY b2", "ON_BREACH bound to WITHIN ... ELSE"),
    ("d := a MUST b WITHIN 2 DAYS ELSE a MUST c; a MAY e THEN REF d", "REF to a term with a deadline"),
    ('a MUST b WITHIN DATETIME("2026-03-20T00:00:00Z") ELSE a MUST c BY DATETIME("2026-03-19T00:00:00Z")',
     "ELSE deadline not after the first deadline"),
    ('a MUST b WITHIN DATETIME("2026-03-20T00:00:00Z") ELSE a MUST c BY DATETIME("2026-03-20T00:00:00Z")',
     "ELSE deadline not after the first deadline"),
])
def test_within_else_rejections(terms, why):
    assert rejected(spec(terms=terms)) == [why]


def test_only_the_outermost_construct_is_reported():
    assert rejected(spec(terms="a MUST b AND a MUST c(1)")) == ["AND (term)"]


# --- conditional terms, named terms, DEFAULT --------------------------------

G = "g : Integer METADATA, f : Boolean METADATA"


@pytest.mark.parametrize("terms, expected", [
    ("IF g > 1 THEN a MUST b ELSE a MAY c",
     '(if (lt (const (int 1)) (name (path "g"))) (must "a" "b" (none) (none)) (may "a" "c" (true)))'),
    ("IF g > 1 THEN a MUST b",
     '(if (lt (const (int 1)) (name (path "g"))) (must "a" "b" (none) (none)) (skip))'),
    ("IF g > 1 THEN a MUST b ELIF g > 0 THEN a MUST c",
     '(if (lt (const (int 1)) (name (path "g"))) (must "a" "b" (none) (none)) '
     '(if (lt (const (int 0)) (name (path "g"))) (must "a" "c" (none) (none)) (skip)))'),
    ("IF g > 1 THEN a MUST b ELIF g > 0 THEN a MUST c ELSE a MUST d",
     '(if (lt (const (int 1)) (name (path "g"))) (must "a" "b" (none) (none)) '
     '(if (lt (const (int 0)) (name (path "g"))) (must "a" "c" (none) (none)) (must "a" "d" (none) (none))))'),
    ("WHEN g > 1 THEN a MUST b",
     '(if (lt (const (int 1)) (name (path "g"))) (must "a" "b" (none) (none)) (skip))'),
    ("IF g > 1 THEN IF g > 2 THEN a MUST b ELSE a MUST c",
     '(if (lt (const (int 1)) (name (path "g"))) (if (lt (const (int 2)) (name (path "g"))) '
     '(must "a" "b" (none) (none)) (must "a" "c" (none) (none))) (skip))'),
])
def test_conditional_terms(terms, expected):
    assert f"(terms {expected})" in core(spec(terms=terms, factors=G))


def test_conditional_branch_with_a_deadline_is_rejected():
    assert rejected(spec(terms="IF g > 1 THEN (a MUST b WITHIN 1 DAYS)", factors=G)) == \
        ["deadline in a composite term"]


def test_conditional_needs_a_boolean_condition():
    assert rejected(spec(terms="IF g THEN a MUST b", factors=G)) == ["non-Boolean condition"]


def test_named_term_is_an_element_and_ref_is_its_index():
    c = core(spec(terms="d := a MUST b THEN a MUST c; a MAY e; REF d UNLESS f DO REF d"))
    assert ('(terms (then (must "a" "b" (none) (none)) (must "a" "c" (none) (none))) (may "a" "e" (true)) '
            '(unless (ref 0) (eq (name (path "f")) (const (bool true))) (ref 0)))') in c


@pytest.mark.parametrize("terms, why", [
    ("a MUST b THEN REF d", "REF to an undeclared name"),
    ("a MUST b THEN REF d; d := a MUST c", "REF to a name declared later"),
    ("d := a MUST b THEN REF d", "REF to a name declared later"),
    ("d := a MUST b THEN REF e; e := a MUST c THEN REF d", "REF to a name declared later"),
    ("d := a MUST b WITHIN 1 DAYS; a MAY c THEN REF d", "REF to a term with a deadline"),
    ("a MUST b WITHIN 1 DAYS; h := a ON_BREACH NOTIFY b2; REF h", "REF to a breach handler"),
    ("d := a MUST b; d := a MUST c", "duplicate term name"),
])
def test_bad_references_are_rejected(terms, why):
    assert rejected(spec(terms=terms)) == [why]


def test_named_obligation_keeps_its_deadline_and_handler():
    c = core(spec(terms="d := a MUST b WITHIN 1 DAYS; a ON_BREACH NOTIFY b2"))
    assert '(terms (must "a" "b" (after 86400) (none)) (on_breach "a" (notify "b2")))' in c


@pytest.mark.parametrize("factors, cond, expected", [
    ("g : Optional<Integer> METADATA", "DEFAULT(g, 0) >= 0",
     '(le (const (int 0)) (default (path "g") (const (int 0))))'),
    ("g : Optional<Decimal> METADATA", "DEFAULT(g, 1) == 2.5",
     '(eq (default (path "g") (const (int 1))) (const (dec 25 1)))'),
    ("g : Optional<Boolean> METADATA", "DEFAULT(g, false)",
     '(eq (default (path "g") (const (bool false))) (const (bool true)))'),
    ("g : Optional<Integer> METADATA, h : Integer METADATA", "DEFAULT(g, h) < 3",
     '(lt (default (path "g") (name (path "h"))) (const (int 3)))'),
    ("g : Optional<String> METADATA", 'DEFAULT(g, "x") == "y"',
     '(eq (default (path "g") (const (str "x"))) (const (str "y")))'),
])
def test_default(factors, cond, expected):
    assert f"(always {expected})" in core(spec(invariants=f"i : ALWAYS({cond})", factors=factors))


@pytest.mark.parametrize("factors, cond, why", [
    ("r : Record { x : Integer } METADATA", "DEFAULT(r, 0) == 0", "DEFAULT of a record"),
    ("g : Optional<Integer> METADATA", 'DEFAULT(g, "x") == 0', "DEFAULT fallback of another type"),
    ("g : Optional<Integer> METADATA", "DEFAULT(g, 1 + 1) == 0", "arithmetic"),
    ("g : Optional<Integer> METADATA", "DEFAULT(g, g > 1) == 0", "DEFAULT fallback (not a value)"),
    ("g : Optional<String> METADATA", 'DEFAULT(g, "x")', "non-Boolean condition"),
    ("g : Optional<String> METADATA", 'DEFAULT(g, "x") < "y"', "ordering comparison of a non-number"),
])
def test_default_rejections(factors, cond, why):
    assert rejected(spec(invariants=f"i : ALWAYS({cond})", factors=factors)) == [why]


@pytest.mark.parametrize("within,expected", [
    ("2 DAYS", "(after 172800)"),
    ('DATETIME("2026-06-08T00:00:00Z")', "(at 1780876800)"),
    ("d", '(factor (path "d") 0)'),
    ("d + 1 HOURS", '(factor (path "d") 3600)'),
])
def test_eventually_within(within, expected):
    c = core(spec(factors="f : Boolean METADATA, d : DateTime METADATA",
                  invariants=f"i : EVENTUALLY(f) WITHIN {within}"))
    assert f'(invariant "i" (eventually_within (eq (name (path "f")) (const (bool true))) {expected}))' in c


@pytest.mark.parametrize("within,why", [
    ("2 MONTHS", "calendar unit"),
    ("e", "undeclared factor"),
])
def test_eventually_within_rejections(within, why):
    assert rejected(spec(invariants=f"i : EVENTUALLY(f) WITHIN {within}")) == [why]


def test_and_of_terms_is_rejected():
    assert rejected(spec(terms="a MUST b AND a MUST c")) == ["AND (term)"]


def test_deadline_inside_a_composite_term_is_rejected():
    assert rejected(spec(terms="a MUST b WITHIN 1 DAYS THEN a MUST c")) == \
        ["deadline in a composite term"]


def test_present_of_a_record_is_rejected():
    src = spec(factors="r : Record { x : Integer } METADATA", invariants="i : ALWAYS(PRESENT(r))")
    assert rejected(src) == ["PRESENT of a record"]


def test_metadata_lines():
    src = spec(decl='STANDARD "S1", "S2" JURISDICTION "EU" PROVENANCE_REQUIRED: true '
                    'CURRENCY: "USD"',
               factors="f : Boolean METADATA SOURCE a")
    tr = translate(src)
    assert tr.metadata == ['METADATA STANDARD "S1"', 'METADATA STANDARD "S2"',
                           'METADATA JURISDICTION "EU"', "METADATA PROVENANCE_REQUIRED true",
                           'METADATA CURRENCY "USD"', "METADATA SOURCE f a"]


def test_heuristic_layer_is_metadata():
    tr = translate(spec(factors="f : Integer POLARITY -0.5 THRESHOLD 3 SOURCE a SENSITIVITY_BOUND 1.5",
                        invariants="i : ALWAYS(f >= 0)"))
    assert not tr.rejected
    assert tr.metadata == ["METADATA POLARITY f -0.5", "METADATA THRESHOLD f 3",
                           "METADATA SOURCE f a", "METADATA SENSITIVITY_BOUND f 1.5"]
    assert '(factor "f" (prim int) (none))' in sexp(tr.core)


@pytest.mark.parametrize("terms, factors, why", [
    ("a MUST b", "f : Boolean METADATA, g : Integer METADATA, g : Boolean METADATA", "duplicate factor"),
    ("a MUST b", "f : Boolean METADATA, f : Boolean METADATA", "duplicate factor"),
    ("x MUST b", "f : Boolean METADATA", "undeclared subject"),
    ("x MUST_NOT b", "f : Boolean METADATA", "undeclared subject"),
    ("x MAY b", "f : Boolean METADATA", "undeclared subject"),
    ("a MUST b WITHIN 1 DAYS ELSE x MUST c", "f : Boolean METADATA", "undeclared subject"),
    ("a MUST b THEN x MUST c", "f : Boolean METADATA", "undeclared subject"),
    ("a MUST b WITHIN 1 DAYS; x ON_BREACH TERMINATE", "f : Boolean METADATA", "undeclared subject"),
    ("a MUST b WITHIN 1 DAYS; a ON_BREACH NOTIFY x", "f : Boolean METADATA", "undeclared subject"),
    ("a MUST b WITHIN 1 DAYS; a ON_BREACH ESCALATE_TO x", "f : Boolean METADATA",
     "undeclared subject"),
    ("a MUST b", "f : Boolean METADATA SOURCE x", "undeclared subject"),
    ("a MUST pay(b2)", "f : Boolean METADATA, b2 : Integer METADATA",
     "subject and factor with the same name"),
])
def test_declarations(terms, factors, why):
    assert rejected(spec(terms=terms, factors=factors)) == [why]


@pytest.mark.parametrize("invariants, why", [
    ("i : ALWAYS(f); i : ALWAYS(NOT f)", ["duplicate invariant name"]),
    ("i : SAFETY : ALWAYS(f); j : ALWAYS(f); i : LIVENESS : EVENTUALLY(f)",
     ["duplicate invariant name"]),
    ("i : ALWAYS(f); j : ALWAYS(NOT f)", []),
])
def test_duplicate_invariant_name(invariants, why):
    assert rejected(spec(invariants=invariants)) == why


def test_duplicate_subject_is_rejected():
    src = spec().replace("a : PARTY, b2 : PARTY", "a : PARTY, a : ORACLE")
    assert rejected(src) == ["duplicate subject"]


def test_caused_by_is_rejected():
    assert rejected(spec(factors="f : Boolean METADATA, g : Integer POLARITY 1.0 CAUSED_BY { f WEIGHT 0.5 }")) == \
        ["CAUSED_BY"]


def test_stale_block_needs_max_age():
    assert rejected(spec(factors="f : Boolean METADATA ON_STALE BLOCK")) == \
        ["ON_STALE without MAX_AGE"]
    assert rejected(spec(factors="f : Boolean METADATA MAX_AGE 1 DAYS")) == \
        ["MAX_AGE without ON_STALE"]
    assert '(block 86400)' in core(spec(factors="f : Boolean METADATA MAX_AGE 1 DAYS ON_STALE BLOCK"))


# --- hidden ZK factors (TECHNICAL_REPORT.md sections 2.7 and 2.8) ----------

ZK_DECL = 'PROOF_SYSTEM: GROTH16 CURVE: "BN254"'
Z = "z : ZK<Integer> PROVES(self >= 18) METADATA, f : Boolean METADATA, s : DateTime METADATA"


def zk_spec(terms="a MUST b", factors=Z, invariants="i : ALWAYS(f)", decl=ZK_DECL,
            subjects="a : PARTY, b2 : PARTY"):
    return (f"SPECIFICATION t VERSION 1.0.0 {decl}\n"
            f"SUBJECTS {{ {subjects} }}\n"
            f"TERMS {{ {terms} }}\nFACTORS {{ {factors} }}\nINVARIANTS {{ {invariants} }}\n")


@pytest.mark.parametrize("clause, tag", [
    ("", "hidden_factor"),
    ("WITHOUT REVEALING self", "hidden_factor"),
    ("WITHOUT REVEALING ALL", "factor"),
])
def test_zk_factor_is_hidden_by_default(clause, tag):
    c = core(zk_spec(factors=f"z : ZK<Integer> PROVES(self >= 18) {clause} METADATA, f : Boolean METADATA"))
    assert f'({tag} "z" (prim int) (none))' in c


def test_hash_and_address_are_strings():
    c = core(spec(factors="f : Boolean METADATA, h : Hash METADATA, d : Address METADATA, "
                          "z : ZK<Hash> PROVES(self == \"0x1\") WITHOUT REVEALING ALL METADATA",
                  decl=ZK_DECL, invariants='i : ALWAYS(h == "0xab" OR d == z)'))
    assert '(factor "h" (prim string) (none))' in c
    assert '(factor "d" (prim string) (none))' in c
    assert '(factor "z" (prim string) (none))' in c


@pytest.mark.parametrize("terms, invariants", [
    ("a MUST b", "i : ALWAYS(z >= 18)"),
    ("a MUST b", "i : ALWAYS(PRESENT(z))"),
    ("a MUST b", "i : ALWAYS(DEFAULT(z, 0) >= 18)"),
    ("a MUST b", "i : EVENTUALLY(f) WITHIN z"),
    ("IF z > 1 THEN a MUST b", "i : ALWAYS(f)"),
    ("a MAY b WHEN z == 1", "i : ALWAYS(f)"),
    ("a MUST_NOT b WHEN f AND z == 1", "i : ALWAYS(f)"),
    ("a MUST b BY z", "i : ALWAYS(f)"),
    ("a MUST b BY s FROM z", "i : ALWAYS(f)"),
    ("a MUST b WITHIN 1 DAYS; a ON_BREACH PENALTY 10 * z", "i : ALWAYS(f)"),
])
def test_flow_rule(terms, invariants):
    assert rejected(zk_spec(terms=terms, invariants=invariants, decl=f"{ZK_DECL} {CUR}")) == \
        ["ZK flow rule"]


def test_visible_zk_factor_is_read():
    c = core(zk_spec(factors="z : ZK<Integer> PROVES(self >= 18) WITHOUT REVEALING ALL METADATA",
                     invariants="i : ALWAYS(z >= 18)"))
    assert '(always (le (const (int 18)) (name (path "z"))))' in c


def test_hidden_factor_is_named_in_an_action():
    c = core(zk_spec(terms="a MUST submit_proof(z, f) WITHIN 1 DAYS"))
    assert '(action "submit_proof" (path "z") (path "f"))' in c
    assert rejected(zk_spec(terms="a MUST submit_proof(z.x)")) == ["undeclared field"]


def test_zk_metadata_lines():
    tr = translate(zk_spec(
        subjects='a : PARTY DID "did:example:a", b2 : PARTY',
        factors='z : ZK<Integer> PROVES(self >= 18, self IN RANGE [-5, 7], self IN SET {1, 2}, '
                'HASH(self, salt) == "0x1") BOUND_TO(a, nonce) METADATA SOURCE a, '
                'f : Boolean METADATA, nonce : Hash METADATA, salt : Hash METADATA'))
    assert not tr.rejected
    assert tr.metadata == ["METADATA PROOF_SYSTEM GROTH16", 'METADATA CURVE "BN254"',
                           'METADATA DID a "did:example:a"',
                           "METADATA PROVES z self >= 18", "METADATA PROVES z self IN RANGE [-5, 7]",
                           "METADATA PROVES z self IN SET {1, 2}",
                           'METADATA PROVES z HASH(self, salt) == "0x1"',
                           "METADATA BOUND_TO z a nonce", "METADATA SOURCE z a"]


@pytest.mark.parametrize("decl, subjects, factors, why", [
    ('CURVE: "BN254"', "a : PARTY", Z, "ZK type without PROOF_SYSTEM"),
    ("PROOF_SYSTEM: PLONK", "a : PARTY", Z, "ZK type without CURVE"),
    (ZK_DECL, 'a : PARTY DID "did:x"', "z : ZK<Integer> PROVES(self >= 18) METADATA SOURCE a, "
     "f : Boolean METADATA", "ZK type without BOUND_TO"),
    (ZK_DECL, "a : PARTY", "z : ZK<Integer> PROVES(self >= 18) BOUND_TO(a, f) METADATA, "
     "f : Boolean METADATA", "BOUND_TO subject without DID"),
    (ZK_DECL, 'a : PARTY DID "did:x"', "z : ZK<Integer> PROVES(self >= 18) BOUND_TO(a, n) METADATA, "
     "f : Boolean METADATA", "undeclared nonce"),
    (ZK_DECL, "a : PARTY", 'z : ZK<Integer> PROVES(HASH(self, salt) == "0x1") METADATA, '
     "f : Boolean METADATA", "undeclared salt"),
    (ZK_DECL, "a : PARTY", "z : ZK<Integer> PROVES(self >= 18) PUBLIC_WITNESS(f) METADATA, "
     "f : Boolean METADATA", "PUBLIC_WITNESS"),
    (ZK_DECL, "a : PARTY", "z : Optional<ZK<Integer> PROVES(self >= 18)> METADATA, "
     "f : Boolean METADATA", "nested ZK type"),
])
def test_zk_rejections(decl, subjects, factors, why):
    assert rejected(zk_spec(decl=decl, subjects=subjects, factors=factors)) == [why]


def test_proof_system_without_zk_is_metadata():
    tr = translate(spec(decl=ZK_DECL))
    assert not tr.rejected
    assert tr.metadata == ["METADATA PROOF_SYSTEM GROTH16", 'METADATA CURVE "BN254"']


# --- the checks of wf_block in the translator (errata 2.5.1) ---------------

@pytest.mark.parametrize("terms, why", [
    ("a MUST b THEN a ON_BREACH TERMINATE", "ON_BREACH in a composite term"),
    ("a MUST b OR a ON_BREACH NOTIFY b2", "ON_BREACH in a composite term"),
    ("a MAY b; a ON_BREACH NOTIFY b2", "ON_BREACH bound to no obligation or prohibition"),
    ("a MUST b THEN a MUST c; a ON_BREACH NOTIFY b2", "ON_BREACH bound to no obligation or prohibition"),
    ("a ON_BREACH NOTIFY b2; a MUST b WITHIN 1 DAYS", "ON_BREACH bound to no obligation or prohibition"),
    ("a MUST b WITHIN 1 DAYS; a ON_BREACH NOTIFY b2; a ON_BREACH TERMINATE",
     "two ON_BREACH bound to one norm"),
    ("a MUST b WITHIN 1 DAYS; a ON_BREACH TERMINATE, CURE_BY 1 DAYS",
     "two continuation-determining actions"),
    ("a MUST b WITHIN 1 DAYS; a ON_BREACH CURE_BY 1 DAYS, ESCALATE_TO b2",
     "two continuation-determining actions"),
])
def test_wf_block_rejections(terms, why):
    assert rejected(spec(terms=terms)) == [why]


@pytest.mark.parametrize("terms", [
    "a MUST b WITHIN 1 DAYS; a MAY c; a ON_BREACH TERMINATE",
    "a MUST b WITHIN 1 DAYS; a ON_BREACH NOTIFY b2; a MUST c WITHIN 2 DAYS; a ON_BREACH TERMINATE",
    "a MUST b WITHIN 1 DAYS; b2 MUST c WITHIN 1 DAYS; a ON_BREACH NOTIFY b2; b2 ON_BREACH TERMINATE",
])
def test_wf_block_accepted(terms):
    core(spec(terms=terms))


def test_two_obligations_one_handler_binds_to_the_second():
    c = core(spec(terms="a MUST b WITHIN 1 DAYS; a MUST c WITHIN 2 DAYS; a ON_BREACH TERMINATE"))
    assert '(on_breach "a" (terminate))' in c


def test_duplicate_record_field_is_rejected():
    assert rejected(spec(factors="f : Boolean METADATA, r : Record { x : Integer, x : String } METADATA")) == \
        ["duplicate field"]


@pytest.mark.parametrize("terms, factors, why", [
    ("a MUST b BY g", "f : Boolean METADATA, g : Boolean METADATA", "deadline of a non-DateTime factor"),
    ("a MUST b BY g + 1 DAYS", "f : Boolean METADATA, g : String METADATA",
     "deadline of a non-DateTime factor"),
    ("a MUST b BY g", "f : Boolean METADATA, g : Integer METADATA", "deadline of a non-DateTime factor"),
    ("a MUST b BY r.x", "f : Boolean METADATA, r : Record { x : String } METADATA",
     "deadline of a non-DateTime factor"),
    ("a MUST b FROM g", "f : Boolean METADATA, g : String METADATA", "FROM of a non-DateTime factor"),
    ("a MUST b FROM g", "f : Boolean METADATA, g : Boolean METADATA", "FROM of a non-DateTime factor"),
])
def test_time_from_a_non_datetime_factor_is_rejected(terms, factors, why):
    assert rejected(spec(terms=terms, factors=factors)) == [why]


def test_time_from_a_datetime_factor():
    c = core(spec(terms="a MUST b BY g FROM r.t",
                  factors="f : Boolean METADATA, g : DateTime METADATA, r : Record { t : Optional<DateTime> } METADATA"))
    assert '(must "a" "b" (factor (path "g") 0) (factor (path "r" "t") 0))' in c
    assert rejected(spec(factors="f : Boolean METADATA, g : Boolean METADATA",
                         invariants="i : EVENTUALLY(f) WITHIN g")) == ["deadline of a non-DateTime factor"]


def test_iso_times_need_ascii_digits():
    assert iso_seconds("2026-01-01T00:00:00Z") == 1767225600
    assert iso_seconds("\uff12026-01-01T00:00:00Z") is None
    assert iso_seconds("2026-01-01T00:00:00Z\n") is None


# --- the scenario driver (errata 2.5.1) ------------------------------------

@pytest.mark.parametrize("text, expected", [
    (r'(str "a\nb")', ["str", "a\nb"]),
    (r'(str "a\tb")', ["str", "a\tb"]),
    (r'(str "a\\b")', ["str", "a\\b"]),
    (r'(str "a\"b")', ["str", 'a"b']),
    (r'(str "a\\qb")', ["str", "a\\qb"]),
    ('(str "a\nb\tc\rd")', ["str", "a\nb\tc\rd"]),
])
def test_scenario_strings_are_read_as_written(text, expected):
    assert read_sexp(text) == expected


# A backslash was once dropped before a character that no escape has: "\u0430" was
# the string u0430, and a prohibition that names the letter did not apply.
@pytest.mark.parametrize("text, message", [
    (r'(str "a\qb")', r'line 1: \q is not an escape: '),
    ('; note\n(str "a\n' + r'\u0430")', r'line 3: \u is not an escape: '),
    (r'(str "a\r")', r'line 1: \r is not an escape: '),
    (r'(str "\N")', r'line 1: \N is not an escape: '),
    ('(str "\\\n")', r'line 1: \ before U+000A is not an escape: '),
    ('(str "\\\r")', r'line 1: \ before U+000D is not an escape: '),
    ('(str "\\\u200b")', r'line 1: \ before U+200B is not an escape: '),
])
def test_another_character_after_a_backslash_is_an_error(text, message):
    with pytest.raises(ScenarioError) as e:
        read_sexp(text)
    assert str(e.value) == message + r'a string has \n, \t, \" and \\, and any other character is written itself'


# CR CR LF in the file is CR LF in the text that read_scenario gives.
@pytest.mark.parametrize("text, line", [('(str "a\r\nb")', 1), ('(str "a\r\\nb")', 1), ('(a\n "b\n\r\\n")', 3),
                                        ('; \r\n(a "b"\r\n c "\r\r\n")', 3), ('("a\r\n" (b))', 1)])
def test_a_cr_before_a_line_end_in_a_string_of_a_scenario_is_an_error(text, line):
    with pytest.raises(ScenarioError) as e:
        read_sexp(text)
    assert str(e.value) == (f"line {line}: U+000D before a line end in a string: CR LF is read as LF, "
                            "and a string with CR LF in it is written in JSON")
    read_sexp(text, crlf=True)  # the core term of a specification that names such a string


@pytest.mark.parametrize("end", ["\n", "\r", "\r\n"])
def test_a_comment_ends_with_its_line(end):
    assert read_sexp(f'(a ; b{end} c){end}; d{end}') == ["a", "c"]


@pytest.mark.parametrize("end", ["\n", "\r\n"])
def test_the_file_of_a_scenario_is_read_with_its_cr(end, tmp_path):
    """CR LF is LF; a CR alone in a string stays a CR in the input of the evaluator."""
    f = tmp_path / "t.scn"
    f.write_bytes(('(scenario s (spec "examples/core/core_sequence.triel")\n (entry "2026-01-01T00:00:00Z" (activate) '
                   '(data (f (str "a\nb\rc")))))\n').replace("\n", end).encode("utf-8"))
    assert read_scenario(f).endswith('(str "a\nb\rc")))))\n')
    r = subprocess.run([sys.executable, str(PARSER / "triel_eval.py"), "--input", str(f)], capture_output=True)
    assert r.returncode == 0 and b'(str "a\nb\rc")' in r.stdout.replace(os.linesep.encode(), b"\n"), r


@pytest.mark.parametrize("text", ['(str "ab', '(str "ab\\', '"'])
def test_unterminated_string_is_an_error(text):
    with pytest.raises(ScenarioError):
        read_sexp(text)


def test_a_scenario_that_is_not_utf_8_is_an_error_with_its_line(tmp_path):
    f = tmp_path / "t.scn"
    f.write_bytes('(scenario s\r\n (spec "\u0434"))'.encode("cp1251"))
    with pytest.raises(ScenarioError, match=r"^line 2: the file is not UTF-8 \(byte 0xE4\)$"):
        read_scenario(f)
    r = subprocess.run([sys.executable, str(PARSER / "triel_eval.py"), str(f)], capture_output=True, text=True, encoding="utf-8")
    assert (r.returncode, r.stdout) == (1, "") and r.stderr == f"{f}: line 2: the file is not UTF-8 (byte 0xE4)\n"


@pytest.mark.parametrize("event", ["(arrive (f))", "(act (a) go must)", "(act (a b) go must)", "(act a go (must))", "(arrive ())"])
def test_a_list_in_the_place_of_a_name_is_no_event(event):
    """It was once read as the name that Python writes for the list, ['f']."""
    scn = read_sexp('(scenario s (spec "x") (entry "2026-01-01T00:00:00Z" (activate) (data)) '
                    f'(entry "2026-01-01T00:00:00Z" {event} (data)))')
    with pytest.raises(ScenarioError, match="^not an event: "):
        scenario_input(scn)
    scenario_input(read_sexp('(scenario s (spec "x") (entry "2026-01-01T00:00:00Z" (activate) (data)) '
                             '(entry "2026-01-01T00:00:00Z" (arrive "f") (data)) '
                             '(entry "2026-01-01T00:00:00Z" (act "a b" go "must") (data)))'))


def scenario(data='(data (f (bool true)))', time="2026-01-01T00:00:00Z"):
    return read_sexp(f'(scenario s (spec "examples/core/core_sequence.triel") '
                     f'(entry "{time}" (activate) {data}))')


@pytest.mark.parametrize("data", [
    "(data (f (int 1_000)))",
    "(data (f (int \u0661)))",
    "(data (f (int +1)))",
    "(data (f (bool true)) (f (bool false)))",
    "(data (r (record (x (int 1)) (x (int 2)))))",
])
def test_bad_scenario_data_is_rejected(data):
    with pytest.raises(ScenarioError):
        scenario_input(scenario(data))


def test_scenario_integers():
    _, trace = scenario_input(scenario("(data (f (int -12)))"))
    assert trace[1][3] == ["data", ["f", ["int", -12]]]


def test_spec_path_is_relative_to_the_repository(tmp_path, monkeypatch):
    monkeypatch.chdir(tmp_path)
    (tmp_path / "examples/core").mkdir(parents=True)
    (tmp_path / "examples/core/core_sequence.triel").write_text("not TRIEL", encoding="utf-8")
    assert find_spec(read_sexp('"examples/core/core_sequence.triel"')) == \
        REPO / "examples/core/core_sequence.triel"
    with pytest.raises(ScenarioError):
        find_spec(read_sexp('"examples/core/missing.triel"'))


def test_times_are_not_reordered_by_the_driver():
    scn = read_sexp('(scenario s (spec "examples/core/core_sequence.triel") '
                    '(entry "2026-01-02T00:00:00Z" (activate) (data)) '
                    '(entry "2026-01-01T00:00:00Z" (tick) (data)))')
    _, trace = scenario_input(scn)
    assert [e[1] for e in trace[1:]] == [1767312000, 1767225600]


# --- command-line behaviour ----------------------------------------------

def run(args, **kw):
    return subprocess.run([sys.executable] + args, capture_output=True, text=True, encoding="utf-8",
                          **kw)


def test_exit_codes(tmp_path):
    ok, bad, broken = tmp_path / "ok.triel", tmp_path / "bad.triel", tmp_path / "broken.triel"
    ok.write_text(spec(), encoding="utf-8")
    bad.write_text(spec(terms="a MUST b AND a MUST c"), encoding="utf-8")
    broken.write_text("SPECIFICATION", encoding="utf-8")
    t2c = str(PARSER / "triel_to_core.py")
    assert run([t2c, str(ok)]).returncode == 0
    r = run([t2c, str(bad)])
    assert r.returncode == 2 and "REJECTED: AND (term)" in r.stdout
    assert run([t2c, str(broken)]).returncode == 1


def test_deep_nesting_is_an_error_not_a_crash(tmp_path):
    deep = tmp_path / "deep.triel"
    deep.write_text(spec(invariants="i : ALWAYS(" + "(" * 400 + "f" + ")" * 400 + ")"),
                    encoding="utf-8")
    r = run([str(PARSER / "triel_to_core.py"), str(deep)])
    assert r.returncode == 1 and "nested too deeply" in r.stderr and "Traceback" not in r.stderr
    scn = tmp_path / "deep.scn"
    scn.write_text("(scenario s " + "(" * 5000 + ")" * 5000 + ")", encoding="utf-8")
    r = run([str(PARSER / "triel_eval.py"), str(scn)])
    assert r.returncode == 1 and "nested too deeply" in r.stderr and "Traceback" not in r.stderr


@pytest.mark.parametrize("literal", ['"\\uD83D\\uDE00"', '"\\uD83D"'])
def test_surrogate_escape_is_rejected_not_a_crash(literal, tmp_path):
    src = tmp_path / "surrogate.triel"
    src.write_text(spec(invariants=f"i : ALWAYS(s == {literal})", factors="s : String METADATA"),
                   encoding="utf-8")
    r = run([str(PARSER / "triel_to_core.py"), str(src)])
    assert r.returncode == 2, r.stderr
    assert r.stdout.splitlines()[-1] == "REJECTED: surrogate escape"


@pytest.mark.parametrize("terms", [
    'a MUST pay("\\uDFFF")',
    'a MUST b BY DATETIME("2026-01-01T00:00:00Z\\uD800")',
])
def test_surrogate_escape_in_an_argument_or_datetime_is_rejected(terms):
    assert rejected(spec(terms=terms)) == ["surrogate escape"]


def test_unicode_escape_outside_the_surrogates():
    c = core(spec(invariants='i : ALWAYS(s == "\\u00e9\\uFFFD")', factors="s : String METADATA"))
    assert '(const (str "\u00e9\ufffd"))' in c


# --- hidden characters (formal/core/CORE.md, section 10.6) -----------------
#
# Every hidden character in this file is written as chr() of its code point, and
# every TRIEL escape is built by escape(), so the file itself holds none.

HIDDEN_KINDS = {
    "bidirectional controls": [0x202A, 0x202B, 0x202C, 0x202D, 0x202E, 0x2066, 0x2067, 0x2068, 0x2069],
    "zero width": [0x200B, 0x200C, 0x200D, 0x2060],
    "byte order mark": [0xFEFF],
    "soft hyphen": [0x00AD],
    "no-break space": [0x00A0],
    "line and paragraph separators": [0x2028, 0x2029],
    "C0 controls": [0x0000, 0x001B],
    "DEL": [0x007F],
    "C1 controls": [0x0085],
    "private use": [0xE000],
    "unassigned": [0x0378],
    "outside the Basic Multilingual Plane": [0xE0001, 0x1D173],
    "invisible printable characters": [0x034F, 0x115F, 0x1160, 0x17B4, 0x180B, 0x180F, 0x2800, 0x3164,
                                       0xFE00, 0xFE0F, 0xFFA0, 0xFFFC, 0x13441, 0x13442, 0x16FE4, 0x1D159,
                                       0xE0100, 0xE01EF],
}
HIDDEN_CODE_POINTS = [cp for group in HIDDEN_KINDS.values() for cp in group]


def hidden(cp):
    return f"hidden character U+{cp:04X}"


def escape(cp, lower=False):
    """The escape of a code point of the Basic Multilingual Plane in a TRIEL string."""
    digits = f"{cp:04X}"
    return "\\u" + (digits.lower() if lower else digits)


def commented(subject="a", line="", block="", string="ok", terms=None):
    """A specification with a -- comment, a {- -} comment, a subject, a term and
    a string literal of a condition, each of which a test can fill."""
    return ("SPECIFICATION t VERSION 1.0.0\n"
            f"-- a note{line}\n"
            f"{{- a block{block} -}}\n"
            f"SUBJECTS {{ {subject} : PARTY, b2 : PARTY }}\n"
            f"TERMS {{ {terms or subject + ' MUST b'} }}\n"
            "FACTORS { f : Boolean METADATA, s : String METADATA }\n"
            f'INVARIANTS {{ i : ALWAYS(s == "{string}") }}\n')


IN_DATETIME = "in DATETIME as an escape"


def places(cp):
    """Each place where the character can stand, with a specification that holds it there."""
    ch = chr(cp)
    out = {"in a -- comment": commented(line=ch),
           "in a {- -} comment": commented(block=ch),
           "in a string literal as itself": commented(string="a" + ch + "b"),
           "in an identifier": commented(subject="a" + ch)}
    if cp <= 0xFFFF:
        out.update({
            "in a string literal as an escape": commented(string="a" + escape(cp) + "b"),
            "in a string literal as an escape in lower case": commented(string="a" + escape(cp, lower=True) + "b"),
            "in a string argument of an action as an escape": commented(terms=f'a MUST pay("x{escape(cp)}")'),
            IN_DATETIME: commented(terms=f'a MUST b BY DATETIME("2026-01-01T00:00:00Z{escape(cp)}")'),
        })
    if cp == 0xFEFF:
        out["as the first character of a text given to translate"] = ch + commented()
    return out


def test_the_specifications_of_the_places_are_accepted_without_the_character():
    assert rejected(commented()) == []
    assert rejected(commented(terms='a MUST pay("x")')) == []
    assert rejected(commented(terms='a MUST b BY DATETIME("2026-01-01T00:00:00Z")')) == []


def test_the_kinds_are_hidden_and_distinct():
    assert len(set(HIDDEN_CODE_POINTS)) == len(HIDDEN_CODE_POINTS) == 44
    for cp in HIDDEN_CODE_POINTS:
        assert hidden_characters("a" + chr(cp)) == [(1, 2, cp)], f"U+{cp:04X}"


@pytest.mark.parametrize("cp", HIDDEN_CODE_POINTS, ids=[f"U+{cp:04X}" for cp in HIDDEN_CODE_POINTS])
def test_a_hidden_character_is_rejected_in_each_place(cp):
    for where, text in places(cp).items():
        expected = [hidden(cp)]
        if where == IN_DATETIME:  # the text is not a date either
            expected = sorted(expected + ["DATETIME not ISO-8601 UTC"])
        assert rejected(text) == expected, where


@pytest.mark.parametrize("cp", [0x202E, 0x200B, 0x0000, 0xE0001],
                         ids=["U+202E", "U+200B", "U+0000", "U+E0001"])
def test_a_raw_hidden_character_leaves_no_header(cp):
    tr = translate(commented(line=chr(cp)))
    assert sorted(tr.rejected) == [hidden(cp)] and tr.name is None and tr.metadata == [] and tr.core is None


def test_one_reason_for_each_distinct_code_point():
    raw = commented(line=chr(0x202E) * 2, block=chr(0x200B), string="x" + chr(0x202E) + "y")
    assert rejected(raw) == [hidden(0x200B), hidden(0x202E)]
    escaped = commented(string=escape(0x202E) + "x" + escape(0x202E, lower=True) + escape(0x2066))
    assert rejected(escaped) == [hidden(0x202E), hidden(0x2066)]


@pytest.mark.parametrize("terms", ["a MUST b AND a MUST c", "a MUST", "a MUST b BY DATETIME(\"2026\")"],
                         ids=["a rejected construct", "a parse error", "a bad DATETIME"])
def test_a_raw_hidden_character_beside_another_defect_gives_its_reason_alone(terms):
    assert rejected(commented(line=chr(0x202E), terms=terms)) == [hidden(0x202E)]
    assert rejected(commented(subject="a" + chr(0x200D), terms=terms)) == [hidden(0x200D)]


def test_an_escape_gives_its_reason_beside_the_other_reasons():
    assert rejected(commented(terms="a MUST b AND a MUST c")) == ["AND (term)"]
    text = commented(string="x" + escape(0x202E) + "y", terms="a MUST b AND a MUST c")
    assert rejected(text) == ["AND (term)", hidden(0x202E)]


@pytest.mark.parametrize("text", [
    commented(line=chr(9) + "x", block=chr(9) + "x" + chr(10) + "y"),
    commented(string="a" + chr(9) + "b"),
    commented(string="a\\tb\\nc"),
    commented(string="a" + escape(0x9) + "b" + escape(0xA) + "c"),
    commented(string="a" + escape(0xD) + escape(0xA) + "b"),
    commented(string="a" + escape(0xD, lower=True) + escape(0xA, lower=True) + "b"),
    commented().replace("\n", "\r\n"),
    commented(line=" " + chr(0xE9) + " правило 規則", block=" " + chr(0x2115) + " " + chr(0x1D539)),
    commented(string=chr(0xE9) + " правило 規則"),
    commented(string=escape(0xD7FB) + escape(0xF900)),
    commented(string=escape(0xE9, lower=True) + escape(0xFFFD)),
    commented(string=chr(0x20) + "~"),
], ids=["TAB and LF in comments", "TAB in a string", "\\t and \\n in a string",
        "\\u0009 and \\u000A in a string", "\\u000D\\u000A in a string", "\\u000d\\u000a in a string",
        "CR LF line ends", "printable characters outside ASCII in comments",
        "printable characters outside ASCII in a string", "U+D7FB and U+F900 by escape",
        "U+00E9 and U+FFFD by escape", "U+0020 and U+007E"])
def test_what_is_not_hidden_is_accepted(text):
    assert rejected(text) == []


def test_the_characters_next_to_the_surrogates_are_in_the_term():
    c = core(commented(string=escape(0xD7FB) + escape(0xF900)))
    assert f'(const (str "{chr(0xD7FB)}{chr(0xF900)}"))' in c


def test_cr_lf_line_ends_give_the_core_of_lf_line_ends():
    assert core(commented().replace("\n", "\r\n")) == core(commented())


@pytest.mark.parametrize("text", [
    commented(line="x\ry"),
    commented(block="x\ry"),
    commented() + "\r",
    commented().replace("\n", "\r"),
    commented(line="x\r\r"),
    commented(string="a" + escape(0xD) + "b"),
    commented(string="a" + escape(0xA) + escape(0xD) + "b"),
    commented(terms=f'a MUST pay("{escape(0xD)}")'),
], ids=["in a -- comment", "in a {- -} comment", "at the end of the text",
        "CR line ends", "CR before CR LF", "\\u000D alone in a string", "\\u000A\\u000D in a string",
        "\\u000D in an action argument"])
def test_a_cr_not_followed_by_lf_is_rejected(text):
    assert rejected(text) == [hidden(0x000D)]


def test_hidden_characters_gives_line_column_and_code_point():
    assert hidden_characters("") == []
    assert hidden_characters("a\tb\r\n c ~\n") == []
    text = ("ab" + chr(0x202E) + "\n"
            + "\tc\r\n"
            + chr(0x1D173) + "d\r\re" + chr(0x0000) + "\n"
            + chr(0xE9) + chr(0xFEFF) + "\r")
    assert hidden_characters(text) == [(1, 3, 0x202E), (3, 1, 0x1D173), (3, 3, 0x000D), (3, 4, 0x000D),
                                       (3, 6, 0x0000), (4, 2, 0xFEFF), (4, 3, 0x000D)]


# The table of hidden characters is that of Unicode 15.0.0 (parser/hidden_characters.txt): on a
# Python with another version of Unicode, str.isprintable is not the rule, so the tests that
# compare the table with it run only where the version is 15.0.0 (Python 3.12, the Python of CI);
# tools/test_hidden_table.py checks the table on every Python.
UNICODE_15_0_0 = unicodedata.unidata_version == "15.0.0"


@pytest.mark.skipif(not UNICODE_15_0_0, reason="isprintable follows Unicode 15.0.0 on Python 3.12 only")
def test_hidden_characters_follows_isprintable_and_the_invisible_characters():
    invisible = {cp for first, last in INVISIBLE_CHARACTERS for cp in range(first, last + 1)}
    for cp in range(0x0000, 0x3400):  # the scripts and symbols of the BMP up to the CJK ideographs
        c = chr(cp)
        expected = [] if c in "\t\n" or (c.isprintable() and cp not in invisible) else [(1, 1, cp)]
        assert hidden_characters(c) == expected, f"U+{cp:04X}"


def core_md_item():
    lines = [line for line in (REPO / "formal/core/CORE.md").read_text(encoding="utf-8").splitlines()
             if line.startswith("- A hidden character is rejected")]
    assert len(lines) == 1
    return lines[0]


def test_invisible_characters_are_the_ranges_that_core_md_names():
    assert len(INVISIBLE_CHARACTERS) == 14
    for first, last in INVISIBLE_CHARACTERS:
        assert first <= last, f"U+{first:04X}"
        for cp in range(first, last + 1):
            if UNICODE_15_0_0:  # printable in Unicode 15.0.0, not in every version (U+180F)
                assert chr(cp).isprintable(), f"U+{cp:04X}"
            assert hidden_characters(chr(cp)) == [(1, 1, cp)], f"U+{cp:04X}"
    item = core_md_item()
    named = item[item.index("Default_Ignorable_Code_Point"):item.index("(the ranges of `INVISIBLE_CHARACTERS`")]
    ranges = [(int(a, 16), int(b or a, 16))
              for a, b in re.findall(r"U\+([0-9A-F]{4,6})(?:[^\x00-\x7f]U\+([0-9A-F]{4,6}))?", named)]
    assert sorted(ranges) == sorted(INVISIBLE_CHARACTERS)
    blanks = [r for r in ranges if r[0] in (0x2800, 0xFFFC, 0x13441, 0x16FE4, 0x1D159)]
    assert ranges == sorted(set(ranges) - set(blanks)) + sorted(blanks)  # those that stand for a blank are named last
    for words in ("TAB (U+0009)", "LF (U+000A)", "CR (U+000D) when the next character is LF",
                  "Unicode 15.0.0", '"hidden character U+XXXX"'):
        assert words in item, words


@pytest.mark.parametrize("literal", [escape(0xD800), "a" + escape(0xD83D) + escape(0xDE00) + "b",
                                     escape(0xDFFF, lower=True)],
                         ids=["\\uD800", "\\uD83D\\uDE00", "\\udfff"])
def test_a_surrogate_escape_gives_surrogate_escape_alone(literal):
    assert rejected(commented(string=literal)) == ["surrogate escape"]
    assert rejected(commented(terms=f'a MUST pay("{literal}")')) == ["surrogate escape"]


def test_a_surrogate_escape_beside_another_hidden_escape():
    # The surrogate keeps its own reason; the other character gives its own.
    assert rejected(commented(string=escape(0xD800) + escape(0x202E))) == [hidden(0x202E), "surrogate escape"]


# --- a hidden character in a string of the data (hidden_fault, stage 2.6z) ------------
#
# The words of the refusal of triel check, of the library of a host and of the gate:
# the first hidden character of the whole string, its code, its name and its place in
# characters from 1, line ends counted.

def fault_words(cp, name, k):
    return f"has the hidden character U+{cp:04X}" + (f" ({name})" if name else "") + f" at character {k} of the string"


@pytest.mark.parametrize("text, cp, name, k", [
    (chr(0x202E) + "evil", 0x202E, "RIGHT-TO-LEFT OVERRIDE", 1),
    ("ev" + chr(0x200B) + "il", 0x200B, "ZERO WIDTH SPACE", 3),
    ("ab\ncd\nev" + chr(0x200B) + "il", 0x200B, "ZERO WIDTH SPACE", 9),
    ("ab\r\ncd\r\nev" + chr(0x200B) + "il", 0x200B, "ZERO WIDTH SPACE", 11),
    (chr(0x1F600) + "ev" + chr(0x200B) + "il", 0x200B, "ZERO WIDTH SPACE", 4),
    ("e" + chr(0x202E) + "v" + chr(0x200B) + "il", 0x202E, "RIGHT-TO-LEFT OVERRIDE", 2),
    ("x" + chr(0x200B) + chr(0x202E), 0x200B, "ZERO WIDTH SPACE", 2),
    ("evil\r", 0x000D, "", 5),
    ("a\rb\r\n", 0x000D, "", 2),
    ("ab" + chr(0x0378), 0x0378, "", 3),
    ("\t" + chr(0x10FFFD), 0x10FFFD, "", 2),
    ("a" + chr(0xE0001), 0xE0001, "LANGUAGE TAG", 2),
    ("evil" + chr(0xA0), 0x00A0, "NO-BREAK SPACE", 5),
], ids=["the first character", "inside", "after LF", "after CR LF", "after a character outside the BMP",
        "the first of two", "two in a row", "CR alone, no name", "CR before a letter", "unassigned, no name",
        "six digits", "five digits", "U+00A0"])
def test_hidden_fault_names_the_first_hidden_character_and_its_place(text, cp, name, k):
    assert hidden_fault(text) == fault_words(cp, name, k)


@pytest.mark.parametrize("text", ["", "evil", "a\tb\nc", "a\r\nb\r\n", "\r\n", "\t\n",
                                  "caf" + chr(0xE9) + " " + chr(0x435) + "vil " + chr(0x898F) + " " + chr(0x1F600),
                                  "cafe" + chr(0x301)],
                         ids=["empty", "ASCII", "TAB and LF", "CR LF", "CR LF alone", "TAB and LF alone",
                              "letters of other scripts", "not in NFC"])
def test_hidden_fault_leaves_alone_what_is_not_hidden(text):
    assert hidden_fault(text) is None


@pytest.mark.parametrize("cp", HIDDEN_CODE_POINTS, ids=[f"U+{cp:04X}" for cp in HIDDEN_CODE_POINTS])
def test_hidden_fault_gives_the_code_of_every_hidden_kind(cp):
    """Every code point of HIDDEN_CODE_POINTS gives its code, with its name in Unicode 15.0.0
    from the table (HIDDEN_NAMES) when it has one, and the character is never in the words."""
    words = hidden_fault("ab" + chr(cp) + "c")
    assert words == fault_words(cp, HIDDEN_NAMES.get(cp, ""), 3)
    assert chr(cp) not in words


def test_an_escape_in_a_string_printed_as_metadata_is_printed_as_written():
    tr = translate(spec(decl=f'JURISDICTION "E{escape(0x202E)}U"'))
    assert not tr.rejected
    assert tr.metadata == [f'METADATA JURISDICTION "E{escape(0x202E)}U"']


def test_read_specification(tmp_path):
    f = tmp_path / "s.triel"
    f.write_bytes(b"\xef\xbb\xbfa\r\nb\rc\n")
    assert read_specification(f) == "a\r\nb\rc\n"
    f.write_bytes(b"\xef\xbb\xbf\xef\xbb\xbfa")
    assert read_specification(f) == chr(0xFEFF) + "a"
    f.write_bytes(b"a\xffb")
    with pytest.raises(UnicodeDecodeError):
        read_specification(f)


def write(tmp_path, name, data):
    f = tmp_path / name
    f.write_bytes(data.encode("utf-8") if isinstance(data, str) else data)
    return f


def test_a_hidden_character_in_a_file(tmp_path):
    t2c = str(PARSER / "triel_to_core.py")
    f = write(tmp_path, "h.triel", commented(line=chr(0x202E)))
    g = write(tmp_path, "i.triel", commented(subject="a" + chr(0x200B)))
    k = write(tmp_path, "k.triel", commented(line=chr(0x202E), string="x" + chr(0x2066) + "y"))
    e = write(tmp_path, "e.triel", commented(string="x" + escape(0x2066) + "y"))
    r = run([t2c, str(f)])
    assert (r.returncode, r.stdout) == (2, "REJECTED: hidden character U+202E\n")
    r = run([t2c, str(e)])
    assert (r.returncode, r.stdout.splitlines()) == (2, ["SPEC t", "REJECTED: hidden character U+2066"])
    r = run([t2c, "--actions", str(k)])
    assert (r.returncode, r.stdout) == (2, "REJECTED: hidden character U+202E; hidden character U+2066\n")
    r = run([t2c, "--classify", str(f), str(g), str(k), str(e)])
    assert r.returncode == 0
    assert r.stdout.splitlines() == [f"{e.as_posix()}: REJECTED: hidden character U+2066",
                                     f"{f.as_posix()}: REJECTED: hidden character U+202E",
                                     f"{g.as_posix()}: REJECTED: hidden character U+200B",
                                     f"{k.as_posix()}: REJECTED: hidden character U+202E; hidden character U+2066"]


def test_line_ends_and_byte_order_marks_in_a_file(tmp_path):
    t2c = str(PARSER / "triel_to_core.py")
    lf = write(tmp_path, "lf.triel", commented())
    expected = run([t2c, str(lf)])
    assert expected.returncode == 0 and expected.stdout.startswith("SPEC t\n")
    cr = write(tmp_path, "cr.triel", commented(line="x\ry"))
    crlf = write(tmp_path, "crlf.triel", commented().replace("\n", "\r\n"))
    bom = write(tmp_path, "bom.triel", chr(0xFEFF) + commented())
    both = write(tmp_path, "both.triel", chr(0xFEFF) + commented().replace("\n", "\r\n"))
    two = write(tmp_path, "two.triel", chr(0xFEFF) * 2 + commented())
    for f in (crlf, bom, both):
        r = run([t2c, str(f)])
        assert (r.returncode, r.stdout) == (0, expected.stdout), f.name
    r = run([t2c, "--actions", str(both)])
    assert (r.returncode, r.stdout) == (0, run([t2c, "--actions", str(lf)]).stdout)
    for f, cp in ((cr, 0x000D), (two, 0xFEFF)):
        r = run([t2c, str(f)])
        assert (r.returncode, r.stdout) == (2, f"REJECTED: hidden character U+{cp:04X}\n"), f.name
        r = run([t2c, "--actions", str(f)])
        assert (r.returncode, r.stdout) == (2, f"REJECTED: hidden character U+{cp:04X}\n"), f.name
    r = run([t2c, "--classify", str(cr), str(crlf), str(bom), str(two)])
    assert r.returncode == 0
    assert r.stdout.splitlines() == [f"{bom.as_posix()}: ACCEPTED",
                                     f"{cr.as_posix()}: REJECTED: hidden character U+000D",
                                     f"{crlf.as_posix()}: ACCEPTED",
                                     f"{two.as_posix()}: REJECTED: hidden character U+FEFF"]


def test_a_file_that_is_not_utf8_is_not_read(tmp_path):
    f = write(tmp_path, "latin1.triel", commented(line=" " + chr(0xE9)).encode("latin-1"))
    r = run([str(PARSER / "triel_to_core.py"), str(f)])
    assert r.returncode == 1 and "UnicodeDecodeError" in r.stderr and r.stdout == ""


# --- scenarios ------------------------------------------------------------

SCENARIOS = sorted((REPO / "examples/core/scenarios").glob("*.scn"))


@pytest.mark.parametrize("scn", SCENARIOS, ids=[s.stem for s in SCENARIOS])
def test_scenario_input_is_well_formed(scn):
    r = run([str(PARSER / "triel_eval.py"), str(scn), "--input"], cwd=REPO)
    assert r.returncode == 0 and r.stdout.startswith("(input (spec ")


def needs_evaluator(test):
    if os.path.exists(default_evaluator()):
        return test
    if os.environ.get("TRIEL_REQUIRE_EVALUATOR") != "1":
        return pytest.mark.skip(reason="evaluator not built")(test)

    @functools.wraps(test)
    def fails(*args, **kwargs):
        pytest.fail("evaluator not built: %s (TRIEL_REQUIRE_EVALUATOR=1)" % default_evaluator())
    return fails


@needs_evaluator
@pytest.mark.parametrize("scn", SCENARIOS, ids=[s.stem for s in SCENARIOS])
def test_scenario_matches_the_expected_output(scn):
    r = run([str(PARSER / "triel_eval.py"), str(scn)], cwd=REPO)
    assert r.returncode == 0, r.stderr
    assert r.stdout.splitlines() == scn.with_suffix(".expected").read_text(encoding="utf-8").splitlines()


# --- derived factors: the block DERIVED (formal/core/CORE.md 10.6, rule 14) ----

DF = ("amount : Decimal METADATA, n : Integer METADATA, limit : Decimal METADATA, "
      "alarm : Boolean METADATA, restored : Boolean METADATA, until : DateTime METADATA, "
      "label : String METADATA, flag : Boolean METADATA")


def dspec(derived, terms="a MUST_NOT pay WHEN limit < d", factors=DF, invariants="i : ALWAYS(alarm)",
          decl=""):
    """A specification with the block DERIVED { derived } after FACTORS."""
    return (f"SPECIFICATION t VERSION 1.0.0 {decl}\n"
            "SUBJECTS { a : PARTY, b2 : PARTY }\n"
            f"TERMS {{ {terms} }}\nFACTORS {{ {factors} }}\nDERIVED {{ {derived} }}\n"
            f"INVARIANTS {{ {invariants} }}\n")


@pytest.mark.parametrize("derived, element", [
    ("d := SUM amount ON a pay WITHIN 100 SECONDS",
     '(sum (path "d") (path "amount") (sliding 100) (act "a" "pay"))'),
    ("d := TOTAL amount ON a pay WITHIN 1 DAY",
     '(tot (path "d") (path "amount") (sliding 86400) (act "a" "pay"))'),
    ("d := TOTAL n ON a pay PER 1 DAY",
     '(tot (path "d") (path "n") (calendar 86400 0) (act "a" "pay"))'),
    ("d := SUM amount ON a pay PER 100 SECONDS OFFSET 50 SECONDS",
     '(sum (path "d") (path "amount") (calendar 100 50) (act "a" "pay"))'),
    ("d := COUNT ON a transfer(1, b2, n) WITHIN 1 HOUR",
     '(cnt (path "d") (sliding 3600) (act "a" (action "transfer" (int 1) (path "b2") (path "n"))))'),
    ("d := COUNT ON ARRIVAL alarm WITHIN 0 SECONDS",
     '(cnt (path "d") (sliding 0) (arrive "alarm"))'),
])
def test_derived_numbers_are_the_list_of_the_evaluator(derived, element):
    out = core(dspec(derived))
    assert '(derived ' + element + ')' in out
    assert out.index("(factors ") < out.index("(derived ") < out.index("(terms ")


@pytest.mark.parametrize("derived, element", [
    ("d := RECENT ON ARRIVAL alarm WITHIN 60 SECONDS", '(recent (path "d") (arrive "alarm") 60)'),
    ("d := RUNNING ON a pay WITHIN 25 SECONDS", '(running (path "d") (act "a" "pay") 25)'),
    ("d := RUNNING ON ARRIVAL alarm WITHIN 90 DAYS RESET ON ARRIVAL restored",
     '(since (path "d") (arrive "alarm") (arrive "restored") 7776000)'),
    ("d := RUNNING ON ARRIVAL alarm WITHIN 1 MINUTE RESET ON a stop",
     '(since (path "d") (arrive "alarm") (act "a" "stop") 60)'),
    ("d := OVER ON ARRIVAL alarm AFTER 60 SECONDS", '(over (path "d") (arrive "alarm") 60)'),
    ("d := PAST until", '(past (path "d") (path "until") 0)'),
    ("d := PAST until AFTER 5 MINUTES", '(past (path "d") (path "until") 300)'),
])
def test_derived_truth_values_are_the_list_of_the_evaluator(derived, element):
    assert '(derived ' + element + ')' in core(dspec(derived, terms="a MUST_NOT pay WHEN d"))


def test_derived_list_keeps_the_order_and_not_the_factors():
    out = core(dspec("d := TOTAL amount ON a pay WITHIN 1 DAY, c := COUNT ON a pay WITHIN 1 DAY,",
                     terms="a MUST_NOT pay WHEN limit < d OR c >= 2"))
    assert '(derived (tot (path "d")' in out and out.index('(tot (path "d")') < out.index('(cnt (path "c")')
    assert '(factor "d"' not in out and '(factor "c"' not in out


def test_no_block_no_list():
    assert "(derived" not in core(spec())


@pytest.mark.parametrize("derived, cond, why", [
    ("d := SUM amount ON a pay WITHIN 1 DAY", "d", ["non-Boolean condition"]),
    ("d := TOTAL amount ON a pay WITHIN 1 DAY", "d == true", ["comparison of different types"]),
    ("d := COUNT ON a pay WITHIN 1 DAY", "d == label", ["comparison of different types"]),
    ("d := RECENT ON a pay WITHIN 1 DAY", "d < 1", ["ordering comparison of a non-number"]),
    ("d := PAST until", "d == until", ["comparison of different types"]),
    ("d := COUNT ON a pay WITHIN 1 DAY", "d.x > 1", ["undeclared field"]),
])
def test_a_derived_name_has_the_type_of_its_kind(derived, cond, why):
    assert rejected(dspec(derived, terms=f"a MUST_NOT pay WHEN {cond}")) == why


@pytest.mark.parametrize("derived, cond", [
    ("d := SUM amount ON a pay WITHIN 1 DAY", "d > 2.5 AND d == n"),
    ("d := COUNT ON a pay WITHIN 1 DAY", "d >= 2 AND d == 2.0"),
    ("d := OVER ON a pay AFTER 1 DAY", "d AND d != flag"),
])
def test_a_derived_name_is_read_with_the_type_of_its_kind(derived, cond):
    assert "(derived " in core(dspec(derived, terms=f"a MUST_NOT pay WHEN {cond}"))


ZKF = DF + ", z : ZK<Integer> PROVES(self >= 0) METADATA"


@pytest.mark.parametrize("derived, factors, why", [
    # over a hidden factor
    ("d := SUM z ON a pay WITHIN 1 DAY", ZKF, ["derived factor over a hidden factor"]),
    ("d := COUNT ON ARRIVAL z WITHIN 1 DAY", ZKF, ["derived factor over a hidden factor"]),
    # over another derived name, in any order
    ("e := COUNT ON a pay WITHIN 1 DAY, d := TOTAL e ON a pay WITHIN 1 DAY", DF,
     ["derived factor over a derived name"]),
    ("d := TOTAL e ON a pay WITHIN 1 DAY, e := COUNT ON a pay WITHIN 1 DAY", DF,
     ["derived factor over a derived name"]),
    ("d := RECENT ON ARRIVAL e WITHIN 1 DAY, e := COUNT ON a pay WITHIN 1 DAY", DF,
     ["derived factor over a derived name"]),
    ("d := PAST e, e := PAST until", DF, ["derived factor over a derived name"]),
    # the summand of a sum
    ("d := SUM label ON a pay WITHIN 1 DAY", DF, ["summand not Integer or Decimal"]),
    ("d := TOTAL flag ON a pay WITHIN 1 DAY", DF, ["summand not Integer or Decimal"]),
    ("d := TOTAL until ON a pay WITHIN 1 DAY", DF, ["summand not Integer or Decimal"]),
    ("d := TOTAL o ON a pay WITHIN 1 DAY", DF + ", o : Optional<Decimal> METADATA",
     ["summand not Integer or Decimal"]),
    ("d := TOTAL r ON a pay WITHIN 1 DAY", DF + ", r : Record { x : Decimal } METADATA",
     ["summand not Integer or Decimal"]),
    ("d := TOTAL s ON a pay WITHIN 1 DAY", DF + ", s : Decimal METADATA MAX_AGE 1 HOUR ON_STALE BLOCK",
     ["MAX_AGE on the summand of a sum"]),
    ("d := SUM s ON a pay WITHIN 1 DAY", DF + ", s : Decimal METADATA MAX_AGE 1 HOUR ON_STALE USE_LAST",
     ["MAX_AGE on the summand of a sum"]),
    # names
    ("d := COUNT ON a pay WITHIN 1 DAY, d := COUNT ON a pay WITHIN 2 DAYS", DF, ["duplicate derived name"]),
    ("amount := COUNT ON a pay WITHIN 1 DAY, d := COUNT ON a pay WITHIN 1 DAY", DF,
     ["derived name and factor with the same name"]),
    ("b2 := COUNT ON a pay WITHIN 1 DAY, d := COUNT ON a pay WITHIN 1 DAY", DF,
     ["subject and derived name with the same name"]),
    ("d := TOTAL x ON a pay WITHIN 1 DAY", DF, ["undeclared factor"]),
    ("d := RECENT ON ARRIVAL x WITHIN 1 DAY", DF, ["undeclared factor"]),
    ("d := COUNT ON c pay WITHIN 1 DAY", DF, ["undeclared subject"]),
    ("d := COUNT ON a pay(x) WITHIN 1 DAY", DF, ["action argument (undeclared name)"]),
    # windows and durations
    ("d := TOTAL amount ON a pay PER 0 SECONDS", DF, ["calendar period of 0"]),
    ("d := COUNT ON a pay PER 0 DAYS OFFSET 5 SECONDS", DF, ["calendar period of 0"]),
    ("d := TOTAL amount ON a pay WITHIN 1 MONTH", DF, ["calendar unit"]),
    ("d := TOTAL amount ON a pay PER 1 YEAR", DF, ["calendar unit"]),
    ("d := COUNT ON a pay PER 1 DAY OFFSET 2 BUSINESS_DAYS", DF, ["calendar unit"]),
    ("d := RECENT ON a pay WITHIN 1 MONTH", DF, ["calendar unit"]),
    ("d := OVER ON a pay AFTER 2 YEARS", DF, ["calendar unit"]),
    ("d := PAST until AFTER 1 BUSINESS_DAY", DF, ["calendar unit"]),
    # PAST reads a time
    ("d := PAST n", DF, ["PAST of a non-DateTime factor"]),
    # an offset is below its period; a reset is not the event it resets
    ("d := TOTAL amount ON a pay PER 1 DAY OFFSET 25 HOURS", DF, ["calendar offset not below the period"]),
    ("d := COUNT ON a pay PER 1 HOUR OFFSET 60 MINUTES", DF, ["calendar offset not below the period"]),
    ("d := RUNNING ON a pay WITHIN 1 DAY RESET ON a pay", DF, ["reset equal to the event"]),
    ("d := RUNNING ON ARRIVAL alarm WITHIN 1 DAY RESET ON ARRIVAL alarm", DF, ["reset equal to the event"]),
    # the same event in another spelling: the evaluator matches pay as pay() and a number by its value
    ("d := RUNNING ON a pay WITHIN 1 DAY RESET ON a pay()", DF, ["reset equal to the event"]),
    ("d := RUNNING ON a pay(1.0) WITHIN 1 DAY RESET ON a pay(1.00)", DF, ["reset equal to the event"]),
    ("d := RUNNING ON a pay(1) WITHIN 1 DAY RESET ON a pay(1.0)", DF, ["reset equal to the event"]),
    # a derived name as an action argument, in an event of the block
    ("d := COUNT ON a pay WITHIN 1 DAY, e := COUNT ON a pay(d) WITHIN 1 DAY", DF,
     ["action argument (undeclared name)"]),
])
def test_derived_declaration_rejections(derived, factors, why):
    decl = 'PROOF_SYSTEM: GROTH16 CURVE: "BN254"' if "ZK" in factors else ""
    assert rejected(dspec(derived, terms="a MUST b", factors=factors, decl=decl)) == why


@pytest.mark.parametrize("derived, element", [
    # just below the period, and a reset that differs from the event only in its arguments
    ("d := COUNT ON a pay PER 1 HOUR OFFSET 59 MINUTES", '(cnt (path "d") (calendar 3600 3540) (act "a" "pay"))'),
    ("d := RUNNING ON a pay(1) WITHIN 1 DAY RESET ON a pay(2)",
     '(since (path "d") (act "a" (action "pay" (int 1))) (act "a" (action "pay" (int 2))) 86400)'),
    ("d := RUNNING ON a pay(1) WITHIN 1 DAY RESET ON a pay(\"1\")",
     '(since (path "d") (act "a" (action "pay" (int 1))) (act "a" (action "pay" (str "1"))) 86400)'),
    ("d := RUNNING ON a pay WITHIN 1 DAY RESET ON b2 pay",
     '(since (path "d") (act "a" "pay") (act "b2" "pay") 86400)'),
])
def test_derived_offset_and_reset_accepted(derived, element):
    assert element in core(dspec(derived, terms="a MUST b", factors=DF))


def test_a_derived_name_as_an_action_argument_of_a_norm_is_rejected():
    assert rejected(dspec("d := COUNT ON a pay WITHIN 1 DAY", terms="a MUST_NOT pay(d)")) == \
        ["action argument (undeclared name)"]


def test_a_derived_name_as_the_fallback_of_default_is_read():
    out = core(dspec("d := COUNT ON a pay WITHIN 1 DAY", terms="a MUST_NOT pay WHEN DEFAULT(n, d) > 1"))
    assert '(default (path "n") (name (path "d")))' in out


@pytest.mark.parametrize("terms, invariants, why", [
    ("a MUST_NOT pay WHEN PRESENT(d)", "i : ALWAYS(alarm)", ["PRESENT of a derived name"]),
    ("a MUST_NOT pay WHEN DEFAULT(d, 0) > 1", "i : ALWAYS(alarm)", ["DEFAULT of a derived name"]),
    ("a MUST b", "i : ALWAYS(NOT PRESENT(d))", ["PRESENT of a derived name"]),
    ("a MUST b", "i : ALWAYS(DEFAULT(d, 0) == n)", ["DEFAULT of a derived name"]),
    ("a MUST b; a ON_BREACH PENALTY DEFAULT(d, 0)", "i : ALWAYS(alarm)", ["DEFAULT of a derived name"]),
    # a derived name is a number or a truth value, never a time: the rules of a deadline and of FROM reject it
    # as a deadline, as FROM and as the deadline of EVENTUALLY
    ("a MUST b BY d", "i : ALWAYS(alarm)", ["deadline of a non-DateTime factor"]),
    ("a MUST b BY d + 1 DAY", "i : ALWAYS(alarm)", ["deadline of a non-DateTime factor"]),
    ("a MUST b WITHIN d", "i : ALWAYS(alarm)", ["deadline of a non-DateTime factor"]),
    ("a MUST b BY 1 DAY FROM d", "i : ALWAYS(alarm)", ["FROM of a non-DateTime factor"]),
    ("a MUST b", "i : EVENTUALLY(alarm) WITHIN d", ["deadline of a non-DateTime factor"]),
])
def test_derived_name_in_present_default_deadline_and_from(terms, invariants, why):
    for derived in ("d := COUNT ON a pay WITHIN 1 DAY", "d := PAST until"):
        assert rejected(dspec(derived, terms=terms, invariants=invariants, decl='CURRENCY: "EUR"')) == why


def test_a_derived_name_in_a_penalty_and_an_invariant():
    out = core(dspec("d := TOTAL amount ON a pay WITHIN 1 DAY", terms="a MUST b; a ON_BREACH PENALTY d",
                     invariants="i : ALWAYS(d <= limit)", decl='CURRENCY: "EUR"'))
    assert '(penalty (val (name (path "d"))) (none))' in out
    assert '(le (name (path "d")) (name (path "limit")))' in out


@pytest.mark.parametrize("derived", [
    # the clauses of a factor are not admitted with a derived name
    "d := TOTAL amount ON a pay WITHIN 1 DAY MAX_AGE 1 HOUR",
    "d := TOTAL amount ON a pay WITHIN 1 DAY ON_STALE BLOCK",
    "d := TOTAL amount ON a pay WITHIN 1 DAY SOURCE a",
    "d := TOTAL amount ON a pay WITHIN 1 DAY METADATA",
    "d : Decimal := TOTAL amount ON a pay WITHIN 1 DAY",
    # durations are unsigned; a name is one name; the eight kinds, two windows, two events
    "d := TOTAL amount ON a pay WITHIN -1 DAY",
    "d := PAST until AFTER -5 SECONDS",
    "d := COUNT ON a pay PER 1 DAY OFFSET -1 HOUR",
    "d.e := COUNT ON a pay WITHIN 1 DAY",
    "d := AVG amount ON a pay WITHIN 1 DAY",
    "d := TOTAL amount.x ON a pay WITHIN 1 DAY",
    "d := TOTAL amount ON a pay",
    "d := COUNT ON a pay OFFSET 1 HOUR",
    "d := COUNT ON pay WITHIN 1 DAY",
    "d := COUNT ON ARRIVAL alarm.x WITHIN 1 DAY",
    "d := RECENT ON a pay WITHIN 1 DAY RESET ON a stop",
    "d := OVER ON a pay WITHIN 1 DAY",
    "d := RUNNING ON a pay AFTER 1 DAY",
    "d := PAST until + 1 DAY",
    "",
])
def test_derived_declarations_that_do_not_parse(derived):
    with pytest.raises(UnexpectedInput):
        translate(dspec(derived, terms="a MUST b"))


@pytest.mark.parametrize("word", ["AFTER", "ARRIVAL", "COUNT", "DERIVED", "OFFSET", "OVER", "PAST",
                                  "PER", "RECENT", "RESET", "RUNNING", "SUM", "TOTAL"])
def test_the_words_of_the_block_are_reserved(word):
    with pytest.raises(UnexpectedInput):
        translate(spec(factors=f"{word} : Boolean METADATA", invariants=f"i : ALWAYS({word})"))
    assert core(spec(factors=f"{word.lower()} : Boolean METADATA", invariants=f"i : ALWAYS({word.lower()})"))


def test_the_block_stands_after_factors():
    src = dspec("d := COUNT ON a pay WITHIN 1 DAY")
    moved = src.replace("DERIVED { d := COUNT ON a pay WITHIN 1 DAY }\n", "").replace(
        "INVARIANTS { i : ALWAYS(alarm) }\n", "INVARIANTS { i : ALWAYS(alarm) }\nDERIVED { d := COUNT ON a pay WITHIN 1 DAY }\n")
    with pytest.raises(UnexpectedInput):
        translate(moved)


def test_actions_lists_the_prohibitions_of_a_specification_with_derived_factors(tmp_path):
    f = tmp_path / "d.triel"
    f.write_text(dspec("d := TOTAL amount ON a pay WITHIN 1 DAY",
                       terms="a MUST_NOT pay WHEN limit < d; a MUST_NOT refund(1) WHEN d < 0"), encoding="utf-8")
    r = run([str(PARSER / "triel_to_core.py"), "--actions", str(f)])
    assert r.returncode == 0, r.stderr
    assert [line.rstrip(",") for line in r.stdout.splitlines() if line.startswith("{")] == [
        '{"subject": "a", "action": "pay", "monitors": [1], "monitor_actions": {"1": "pay"}, '
        '"composite_prohibitions": []}',
        '{"subject": "a", "action": "refund", "monitors": [2], "monitor_actions": {"2": "refund(1)"}, '
        '"composite_prohibitions": []}']


@needs_evaluator
def test_a_derived_factor_reaches_the_evaluator(tmp_path):
    """A limit of 0.02 a day on the total with the candidate: the third payment of 0.01 is blocked
    (the case limit_day_total of examples/core/derived, written as a specification)."""
    s = tmp_path / "limit.triel"
    s.write_text(dspec("d := TOTAL amount ON a pay WITHIN 1 DAY"), encoding="utf-8")
    entries = ['(entry "2026-11-02T08:20:00Z" (activate) (data (limit (dec 0.02))))']
    for h in ("09", "10", "11"):
        data = "(data (limit (dec 0.02)) (amount (dec 0.01)))"
        entries += [f'(entry "2026-11-02T{h}:20:00Z" (tick) {data})',
                    f'(entry "2026-11-02T{h}:20:00Z" (act a pay must_not) {data})']
    scn = tmp_path / "limit.scn"
    scn.write_text(f'(scenario limit (spec "{s.as_posix()}")\n  ' + "\n  ".join(entries) + ")\n", encoding="utf-8")
    r = run([str(PARSER / "triel_eval.py"), str(scn)], cwd=REPO)
    assert r.returncode == 0, r.stderr
    assert r.stdout.splitlines() == ["SPEC t", "ACTIVATION OK", "BLOCK OK", "TYPES OK",
                                     "TERM 1 MUST_NOT a pay : BREACHED 1793618400",
                                     "INVARIANT i : U",
                                     "MONITOR 1 : ENTRY 2 ALLOW ENTRY 4 ALLOW ENTRY 6 BLOCK"]


# --- Stage 2.6k: --actions --values ----------------------------------------------
#
# --actions --values prints the elements of --actions with one more key,
# monitor_values: the action of each monitor in the JSON form of a trace, as the
# evaluator compares it, and, for an element whose composite_prohibitions is not
# empty, composite_values: the actions of the prohibitions of its name inside each
# of those terms. The tests of the study 2.6g (research/host26g/REPORT.md, section 2,
# on the branch research26g) and the tests of composite_values.

VALUES_FACTORS = ("f : Boolean METADATA, r : Record { q : Integer } METADATA, "
                  "h : ZK<Integer> PROVES(self >= 1) WITHOUT REVEALING self METADATA")
VALUES_TERMS = ('a MUST_NOT pay WHEN f; a MUST_NOT pay() WHEN f; a MUST_NOT transfer(1) WHEN f; '
                'a MUST_NOT transfer(1.0) WHEN f; a MUST_NOT transfer(-1.50, 2) WHEN f; '
                'a MUST_NOT refund("x\\u00E9\\"") WHEN f; a MUST_NOT pay(b2) WHEN f; '
                'a MUST_NOT pay(f) WHEN f; a MUST_NOT ship(r.q) WHEN f; a MUST_NOT set(true, false) WHEN f; '
                'a MUST_NOT plan(DATETIME("2027-01-01T00:00:00Z")) WHEN f; a MUST_NOT show(h) WHEN f')
VALUES = {1: "pay", 2: "pay",
          3: {"name": "transfer", "args": [{"int": 1}]},
          4: {"name": "transfer", "args": [{"dec": "1.0"}]},
          5: {"name": "transfer", "args": [{"dec": "-1.50"}, {"int": 2}]},
          6: {"name": "refund", "args": [{"str": 'xé"'}]},
          7: {"name": "pay", "args": [{"name": "b2"}]},
          8: {"name": "pay", "args": [{"name": "f"}]},
          9: {"name": "ship", "args": [{"name": "r.q"}]},
          10: {"name": "set", "args": [{"bool": True}, {"bool": False}]},
          11: {"name": "plan", "args": [{"time": "2027-01-01T00:00:00Z"}]},
          12: {"name": "show", "args": [{"name": "h"}]}}


def values_spec(tmp_path, terms=VALUES_TERMS):
    f = tmp_path / "v.triel"
    f.write_text(spec(terms=terms, factors=VALUES_FACTORS, invariants="i : ALWAYS(true)",
                      decl='PROOF_SYSTEM: PLONK CURVE: "BLS12-381"'), encoding="utf-8")
    return f


def actions_json(path, *options):
    import json
    r = run([str(PARSER / "triel_to_core.py"), "--actions", *options, str(path)])
    assert r.returncode == 0, r.stderr
    return r.stdout, json.loads(r.stdout)


def test_actions_values_gives_the_action_of_each_monitor_in_the_form_of_the_trace(tmp_path):
    """A bare action and pay() are the name; an argument that is a name, of a
    subject, a factor, a field or a hidden factor, is {"name": ...} and no
    value is put in its place; a literal is the value as it is written."""
    _, objs = actions_json(values_spec(tmp_path), "--values")
    got = {}
    for o in objs:
        assert list(o) == ["subject", "action", "monitors", "monitor_actions",
                           "composite_prohibitions", "monitor_values"]
        assert list(o["monitor_values"]) == [str(i) for i in o["monitors"]]
        got.update({int(i): v for i, v in o["monitor_values"].items()})
    assert got == VALUES
    assert [(o["subject"], o["action"], o["monitors"]) for o in objs] == [
        ("a", "pay", [1, 2, 7, 8]), ("a", "transfer", [3, 4, 5]), ("a", "refund", [6]),
        ("a", "ship", [9]), ("a", "set", [10]), ("a", "plan", [11]), ("a", "show", [12])]


def test_actions_values_adds_one_key_and_changes_nothing_else(tmp_path):
    """Without --values the output is that of --actions as it was, for the
    translator and for triel actions; with it, the same elements with
    monitor_values after their keys. A prohibition inside a composite term has
    no monitor and so no value in monitor_values: its term stays in
    composite_prohibitions.
    stage 2.6k: by decision 3 of the stage an element whose composite_prohibitions
    is not empty has a second key more, composite_values, the actions of the
    prohibitions of its name inside each of those terms (the study added one key
    only); so both keys are taken out before the elements are compared with those
    of --actions, triel actions --values is compared with --actions --values, and
    the element of pay of the composite specification has composite_values."""
    import json
    composite = values_spec(tmp_path, "a MUST_NOT pay(1) WHEN f; (a MUST_NOT pay(2) WHEN f) THEN (a MUST c); "
                                      "a MUST_NOT c(b2) WHEN f")
    other = tmp_path / "other"
    other.mkdir()
    specs = [REPO / "examples/core/core_hidden.triel", REPO / "examples/core/core_payment.triel",
             REPO / "hosts/claude-code/mandate.triel", values_spec(other), composite]
    added = ("monitor_values", "composite_values")
    for path in specs:
        plain, objs = actions_json(path)
        text, with_values = actions_json(path, "--values")
        assert [{k: v for k, v in o.items() if k not in added} for o in with_values] == objs, path
        assert all(sorted(o["monitor_values"], key=int) == [str(i) for i in o["monitors"]]
                   for o in with_values), path
        assert all(("composite_values" in o) == bool(o["composite_prohibitions"]) for o in with_values), path
        assert all(sorted(o["composite_values"], key=int) == [str(i) for i in o["composite_prohibitions"]]
                   for o in with_values if o["composite_prohibitions"]), path
        assert plain == ("[\n" + ",\n".join(json.dumps(o, ensure_ascii=False) for o in objs) + "\n]\n"
                         if objs else "[]\n"), path
        assert all(k not in o for o in objs for k in added), path
        r = run([str(PARSER / "triel.py"), "actions", str(path)])
        assert (r.returncode, r.stdout) == (0, plain), path
        r = run([str(PARSER / "triel.py"), "actions", "--values", str(path)])
        assert (r.returncode, r.stdout) == (0, text), path
    _, objs = actions_json(composite, "--values")
    assert objs == [
        {"subject": "a", "action": "pay", "monitors": [1], "monitor_actions": {"1": "pay(1)"},
         "composite_prohibitions": [2], "monitor_values": {"1": {"name": "pay", "args": [{"int": 1}]}},
         "composite_values": {"2": [{"name": "pay", "args": [{"int": 2}]}]}},
        {"subject": "a", "action": "c", "monitors": [3], "monitor_actions": {"3": "c(b2)"},
         "composite_prohibitions": [], "monitor_values": {"3": {"name": "c", "args": [{"name": "b2"}]}}}]


def test_values_is_an_option_of_actions(tmp_path):
    f = values_spec(tmp_path)
    t2c = str(PARSER / "triel_to_core.py")
    r = run([t2c, "--values", str(f)])
    assert r.returncode == 2 and r.stdout == "" and "--values is an option of --actions" in r.stderr
    r = run([t2c, "--actions", "--values", "--classify", str(f)])
    assert (r.returncode, r.stdout) == (1, "") and "--actions takes one file" in r.stderr
    bad = tmp_path / "bad.triel"
    bad.write_text(spec(terms="a MUST_NOT pay(nobody) WHEN f"), encoding="utf-8")
    r = run([t2c, "--actions", "--values", str(bad)])
    assert (r.returncode, r.stdout) == (2, "SPEC t\nREJECTED: action argument (undeclared name)\n")


@needs_evaluator
def test_actions_values_are_the_actions_that_the_evaluator_matches(tmp_path):
    """Each value of monitor_values, written as it is as the action of an act
    of a JSON trace, is decided by its monitor, and by the monitors whose
    action is the same for the evaluator: pay and pay(), transfer(1) and
    transfer(1.0). The value of a factor in the place of its name, and a
    string in the place of a subject, are decided by none."""
    import json
    f = values_spec(tmp_path)
    data = {"f": {"bool": False}, "r": {"record": {"q": {"int": 7}}}}
    acts = [VALUES[i] for i in sorted(VALUES)] + [
        {"name": "pay", "args": [{"bool": False}]},   # the value of f, not its name
        {"name": "ship", "args": [{"int": 7}]},       # the value of r.q, not its name
        {"name": "pay", "args": [{"str": "b2"}]},     # a string, not the subject
        {"name": "transfer", "args": [{"dec": "1.00"}]}]
    entries = [{"time": "2026-12-01T09:00:00Z", "event": {"kind": "activate"}, "data": data}]
    for a in acts:
        entries += [{"time": "2026-12-01T09:00:10Z", "event": {"kind": "tick"}, "data": data},
                    {"time": "2026-12-01T09:00:10Z", "data": data,
                     "event": {"kind": "act", "subject": "a", "action": a, "polarity": "must_not"}}]
    trace = tmp_path / "t.json"
    trace.write_text(json.dumps({"scenario": "values", "spec": str(f), "entries": entries}), encoding="utf-8")
    r = run([str(PARSER / "triel.py"), "check", str(f), str(trace), "--json"], cwd=REPO)
    assert r.returncode == 0, r.stdout + r.stderr
    deciding = {}
    for o in json.loads(r.stdout):
        if o["line"] == "MONITOR":
            for d in o["decisions"]:
                deciding.setdefault(d["entry"], set()).add(o["term"])
    same = {1: {1, 2}, 2: {1, 2}, 3: {3, 4}, 4: {3, 4}}
    want = {2 * k: same.get(i, {i}) for k, i in enumerate(sorted(VALUES), 1)}
    want[2 * 16] = {3, 4}                             # transfer(1.00): the number 1
    assert deciding == want


def test_actions_values_composite_values_through_ref_in_the_order_of_the_text(tmp_path):
    """composite_values (decision 3 of stage 2.6k): for each term I of
    composite_prohibitions, under "I", the actions of the prohibitions of the
    subject and the name of the element inside term I, found as
    composite_prohibitions finds them, through REF, in the JSON form of a trace
    and in the order of the text; a bare prohibition is the name. Every term of
    composite_prohibitions has a list that is not empty, and an element without
    composite terms has no composite_values."""
    terms = ("a MUST_NOT pay WHEN f; a MUST c THEN a MUST_NOT pay(1); "
             "a MUST c THEN a MUST_NOT pay(2.0) THEN a MUST_NOT pay(b2); "
             "p := a MUST_NOT pay(3) WHEN f; a MUST c THEN REF p; "
             "a MUST c THEN a MUST_NOT pay; (a MUST_NOT pay(1) WHEN f) OR (a MUST_NOT c WHEN f); "
             "a MUST_NOT ship(1) WHEN f")
    _, objs = actions_json(values_spec(tmp_path, terms), "--values")
    by = {o["action"]: o for o in objs}
    assert by["pay"]["composite_prohibitions"] == [2, 3, 5, 6, 7]
    assert by["pay"]["composite_values"] == {
        "2": [{"name": "pay", "args": [{"int": 1}]}],
        "3": [{"name": "pay", "args": [{"dec": "2.0"}]}, {"name": "pay", "args": [{"name": "b2"}]}],
        "5": [{"name": "pay", "args": [{"int": 3}]}],
        "6": ["pay"],
        "7": [{"name": "pay", "args": [{"int": 1}]}]}
    assert by["pay"]["monitor_values"] == {"1": "pay", "4": {"name": "pay", "args": [{"int": 3}]}}
    assert by["c"] == {"subject": "a", "action": "c", "monitors": [], "monitor_actions": {},
                       "composite_prohibitions": [7], "monitor_values": {}, "composite_values": {"7": ["c"]}}
    assert "composite_values" not in by["ship"]
