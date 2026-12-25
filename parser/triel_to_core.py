#!/usr/bin/env python3
"""
Translator from TRIEL v2.5 to the formal core of formal/core (TRIEL_Exec.thy).

The input is parsed with the reference grammar parser/triel.lark. Every
construct of the specification is either translated into the core, listed as
metadata, or rejected by name. Nothing is dropped silently. Only the outermost
unsupported construct is reported: the translator does not look inside a
construct it rejects.

Usage:
    python3 triel_to_core.py FILE.triel            # header lines and the core AST
    python3 triel_to_core.py --classify PATH ...   # ACCEPTED / REJECTED per file
    python3 triel_to_core.py --actions FILE.triel  # the actions of the prohibitions, as JSON
    python3 triel_to_core.py --actions --values FILE.triel
                                                   # the same, and the actions of the prohibitions in the
                                                   # JSON form of a trace (monitor_values, composite_values)

Exit codes: 0 accepted; 2 rejected, or an argparse usage error (a usage message, no REJECTED: line);
1 a file that cannot be read or parsed, or --actions misused. With --classify, 0 if every file parses.

Conventions of the translation (formal/core/CORE.md, section on the evaluator):
  * DATETIME("YYYY-MM-DDThh:mm:ssZ") is the number of seconds since
    1970-01-01T00:00:00Z. SECOND, MINUTE, HOUR and DAY durations are converted
    to seconds; calendar units (BUSINESS_DAY, MONTH, YEAR) are rejected.
  * A Boolean factor used as a condition, `x`, is `x == true`; `a != b` is
    `NOT (a == b)`. Both are visible in the printed core AST.
  * Numbers are exact. An integer literal is (int N); a decimal literal is
    (dec M K), the rational M / 10^K, so 12.50 is (dec 1250 2). Integer and
    Decimal factors are both numbers; every Integer is a Decimal.
  * `a < b` and `a <= b` are (lt a b) and (le a b); `a > b` is (lt b a) and
    `a >= b` is (le b a). The operands of an ordering comparison must be
    numbers: an Integer or Decimal factor, or a numeric literal.
  * `a == b` and `a != b` need operands of one type, by the rule for the
    fallback of DEFAULT: numbers (Integer and Decimal factors and numeric
    literals, so `g == 2.5` is accepted for an Integer g), strings (String,
    Hash and Address factors and string literals), DateTime (factors and
    DATETIME(...), never a string literal or a number) or Boolean (factors,
    true and false), in either order. Otherwise "comparison of different
    types". An operand whose type was rejected is not checked.
  * IF c THEN t ELIF c2 THEN t2 ELSE e is (if c t (if c2 t2 e)); a missing ELSE
    is (skip), which completes Done at once. WHEN c THEN t is (if c t (skip)).
    The branches are composite terms, so a deadline in a branch is rejected.
  * `name := t` is the element t of the block, in force like any other; REF name
    is (ref K), K the index of that element in the block, counted from 0. A
    reference to an undeclared name or to a name declared at or after the
    reference (so also every cycle) is rejected, and so is a reference to a
    breach handler or to a term with a deadline, whose deadline a composite
    term cannot carry.
  * DEFAULT(f, d) is (default PATH V): the value of f if it is present, else d.
    f must not be a record; d must be a value of the type of f (a literal, a
    factor or another DEFAULT). A Boolean DEFAULT used as a condition is
    `DEFAULT(f, d) == true`.
  * An action with arguments, pay(bob, 100), is (action "pay" ARG ...). An
    argument is a literal (a value) or the name of a subject or a factor
    (a path), which is not evaluated; anything else is rejected.
  * FROM s of an obligation is (at T) or (factor PATH 0), the start of its
    window; a duration in BY counts from it. A factor in a deadline or in FROM
    must be a DateTime. A record type with a field declared twice is rejected. Without FROM it is (none).
    FROM inside a composite term is rejected. (UNTIL is no longer part of an
    obligation: it is a syntax error.)
  * s MUST a WITHIN d ELSE s2 MUST a2 BY d2, at the top level, is
    (must_else S A DL S2 A2 DL2): an obligation with a fallback. The fallback
    must be an obligation without FROM; ELSE in a composite term, FROM with
    ELSE, and a handler bound to such an obligation are rejected. The fallback
    must end after the first deadline: with two DATETIME deadlines this is
    checked here, otherwise by the evaluator at activation.
  * The PENALTY amount is built from numeric literals, Integer and Decimal
    factors and DEFAULT with +, - and * (no division): (penalty P CAP) with
    P ::= (val V) | (add P P) | (sub P P) | (mul P P) | (neg P), and CAP the
    literal of CAP, a number, or (none).
  * A handler binds to the nearest preceding obligation or prohibition of its
    subject at the top level (bound_to in TRIEL_Breach.thy). The checks of
    wf_block are made here too, so that the evaluator never reports BLOCK
    REJECTED for a translated specification: a handler inside a composite term,
    a handler bound to nothing (for example after a permission only), two
    handlers bound to one norm, and a handler with two continuation-determining
    actions are rejected. Section 2.6 defines continuations only for
    obligations, so TERMINATE, CURE_BY and ESCALATE_TO in a handler bound to a
    prohibition are rejected.
  * JURISDICTION, STANDARD, CURRENCY, PROVENANCE_REQUIRED, PROOF_SYSTEM, CURVE,
    the DID of a subject, and the POLARITY, THRESHOLD, SOURCE and
    SENSITIVITY_BOUND of each factor are metadata: they are printed and have no
    semantics in the core. CAUSED_BY is rejected. A subject or a factor declared
    twice is rejected, and so are a subject and a factor with the same name and
    an undeclared subject of a term, a handler, NOTIFY, ESCALATE_TO or SOURCE.
    Two invariants with one name are rejected ("duplicate invariant name"). A
    string literal of a condition, of an action argument or of DATETIME in
    which \\u gives a surrogate (U+D800 to U+DFFF) is rejected
    ("surrogate escape"): it is not a character.
    A hidden character (hidden_characters: one of the table of Unicode 15.0.0,
    hidden_characters.txt; not TAB, LF, or CR before LF) is rejected
    ("hidden character U+XXXX", one reason per code point): anywhere in the
    text as it is, which is then not parsed and has no other reason and no
    header, and in a string literal of a condition, of an action argument or of
    DATETIME after its escapes are expanded. A file is read by
    read_specification: UTF-8, its line ends as they are, one byte order mark
    at the start dropped; CR LF is read as LF.
    A text that can be read in two ways is a syntax error. By the rules of
    TECHNICAL_REPORT.md section 2.9, a factor whose SOURCE is an ORACLE
    requires PROVENANCE_REQUIRED: true, and a PENALTY requires CURRENCY.
  * A ZK<T> factor is a factor of type T; Hash and Address are strings. Without
    WITHOUT REVEALING ALL it is hidden, (hidden_factor NAME TY AGE): the
    evaluator removes it from the data before typing and evaluation. The flow
    rule (TECHNICAL_REPORT.md section 2.7): a hidden factor may be named only as
    an action argument; read anywhere else (a condition, an invariant, PRESENT,
    DEFAULT, PENALTY, a deadline, FROM) it is rejected as "ZK flow rule". Its
    PROVES constraints and BOUND_TO are metadata. Rejected (section 2.8): a ZK
    factor without PROOF_SYSTEM or CURVE, a ZK factor whose SOURCE subject has a
    DID but which has no BOUND_TO, a BOUND_TO subject without a DID, an
    undeclared nonce or salt, PUBLIC_WITNESS, and a ZK type inside another type.
  * The class of an invariant (SAFETY, LIVENESS, FAIRNESS) is a label; the
    verdict depends only on ALWAYS, EVENTUALLY or NEXT.
  * EVENTUALLY(c) WITHIN d is (eventually_within X DL), with the deadline DL
    translated as the deadline of an obligation and resolved at activation.
"""
import argparse
import calendar
import json
import re
import sys
from datetime import datetime, timedelta
from fractions import Fraction
from pathlib import Path

from lark import Lark, Token, Tree, UnexpectedInput

GRAMMAR_PATH = Path(__file__).parent / "triel.lark"

# Every rule of parser/triel.lark, and what the translator does with it.
# "core": translated into the core (possibly with some of its options
# rejected, see the code); "metadata": printed; anything else is the name
# under which the construct is rejected. test_triel_to_core.py checks that
# this table covers exactly the rules of the grammar.
RULES = {
    "start": "core", "specification": "core",
    "declaration_block": "core", "version_literal": "core",
    "standard_ref": "metadata", "jurisdiction_literal": "metadata",
    "import_decl": "IMPORT", "hash_literal": "core",
    "anchor_mode_val": "ANCHOR_MODE", "proof_system_val": "metadata",
    "subject_block": "core", "subject_decl": "core", "role_type": "core",
    "did_literal": "metadata",
    "term_element": "core", "terms_block": "core",
    "named_term_decl": "core", "term_stmt": "core",
    "choice_expr": "core", "parallel_expr": "AND (term)",
    "sequence_expr": "core", "unless_expr": "core", "timeout_expr": "core",
    "base_term": "core", "matched_term": "core", "unmatched_term": "core",
    "term_ref": "core",
    "matched_condition": "core", "unmatched_condition": "core",
    "obligation_stmt": "core", "permission_stmt": "core", "prohibition_stmt": "core",
    "trigger_stmt": "ON ... DO", "unmatched_trigger": "ON ... DO",
    "breach_handler_stmt": "core", "breach_action": "core",
    "contract_ref_stmt": "EXECUTE", "binding": "EXECUTE",
    "factors_block": "core", "factor_decl": "core", "stale_action": "core",
    "polarity_val": "metadata", "factor_source": "metadata",
    "type_expr": "core", "type_base": "core", "primitive_type": "core",
    "composite_type": "core", "field_decl": "core", "enum_ref": "enum type",
    "zk_type": "core", "zk_primitive_type": "core", "zk_constraints": "core",
    "zk_constraint": "metadata", "signed_literal": "metadata", "salt_ref": "core",
    "zk_visibility": "core",
    "cross_modal_block": "CROSS_MODAL", "cross_modal_decl": "CROSS_MODAL",
    "modality_id": "CROSS_MODAL",
    "invariants_block": "core", "invariant_decl": "core", "invariant_type": "metadata",
    "temporal_expr": "core", "causal_expr": "causal invariant",
    "ltl_expr": "LTL formula", "ltl_implication": "LTL formula", "ltl_or": "LTL formula",
    "ltl_until": "LTL formula", "ltl_and": "LTL formula", "ltl_unary": "LTL formula",
    "ltl_atom": "LTL formula", "ltl_op_expr": "LTL formula",
    "ctl_expr": "CTL formula", "ctl_implication": "CTL formula", "ctl_or": "CTL formula",
    "ctl_and": "CTL formula", "ctl_negation": "CTL formula",
    "ctl_path_formula": "CTL formula", "ctl_inner": "CTL formula",
    "state_invariant": "core", "cross_modal_invariant": "CROSS_MODAL_CONSISTENT",
    "event_class": "causal invariant", "param_decl": "causal invariant",
    "modalities_block": "MODALITIES", "modality_conf": "MODALITIES",
    "modality_param": "MODALITIES",
    "expr": "core", "implication_expr": "core", "disjunction_expr": "core",
    "conjunction_expr": "core", "negation_expr": "core", "comparison_expr": "core",
    "arithmetic_expr": "core", "mul_expr": "core", "unary_expr": "core",
    "primary": "core", "presence_expr": "core", "default_expr": "core",
    "if_expr": "IF expression", "let_expr": "LET", "function_call": "function call",
    "comparison_op": "core", "action_expr": "core", "event_expr": "ON ... DO",
    "factor_ref": "core", "deadline_expr": "core", "datetime_expr": "core",
    "state_expr": "LTL formula",
    "literal": "core", "numeric_literal": "core", "signed_numeric_literal": "metadata",
    "boolean_literal": "core", "datetime_literal": "core", "duration_literal": "core",
    "time_unit": "core", "caused_by_entry": "CAUSED_BY", "identifier": "core",
}

UNIT_SECONDS = {"SECOND": 1, "SECONDS": 1, "MINUTE": 60, "MINUTES": 60,
                "HOUR": 3600, "HOURS": 3600, "DAY": 86400, "DAYS": 86400}
CONTINUATIONS = {"TERMINATE", "CURE_BY", "ESCALATE_TO"}
PROHIBITION_CONTINUATION = "§2.6 defines continuations only for obligations"
CALENDAR_UNITS = {"BUSINESS_DAY", "BUSINESS_DAYS", "MONTH", "MONTHS", "YEAR", "YEARS"}
PRIMITIVES = {"Integer": "int", "Decimal": "decimal", "Boolean": "bool", "String": "string",
              "DateTime": "datetime", "Hash": "string", "Address": "string"}
NUMERIC = (["prim", "int"], ["prim", "decimal"])
# The type of a literal (literal_value): "number" for a numeric literal.
LITERAL_TYPES = {"int": "number", "dec": "number", "bool": ["prim", "bool"],
                 "str": ["prim", "string"], "time": ["prim", "datetime"]}
ISO_UTC = re.compile(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z")
# The printable characters that show nothing or blank space, which str.isprintable
# accepts: the code points of the property Default_Ignorable_Code_Point of Unicode 15.0.0
# that are printable, and the six that stand for a blank or for something that is not in the
# text. Pairs (first, last), inclusive (formal/core/CORE.md, section 10.6, further rejections).
INVISIBLE_CHARACTERS = ((0x034F, 0x034F), (0x115F, 0x1160), (0x17B4, 0x17B5), (0x180B, 0x180D), (0x180F, 0x180F),
                        (0x2800, 0x2800), (0x3164, 0x3164), (0xFE00, 0xFE0F), (0xFFA0, 0xFFA0), (0xFFFC, 0xFFFC),
                        (0x13441, 0x13442), (0x16FE4, 0x16FE4), (0x1D159, 0x1D159), (0xE0100, 0xE01EF))
# Every character but TAB, LF and printable ASCII: the only ones that can be hidden.
MAYBE_HIDDEN = re.compile(r"[^\t\n\x20-\x7e]")


def hidden_characters(text: str) -> list[tuple[int, int, int]]:
    """The hidden characters of text: (line, column, code point) of each, line and
    column from 1, the column counted in characters, in the order of the text. A
    character is hidden when its code point is in a range of the table of Unicode
    15.0.0 (is_hidden, HIDDEN_TABLE: the categories Cc, Cf, Cs, Co, Cn, Zl, Zp, Zs
    but U+0020 SPACE, and INVISIBLE_CHARACTERS), whatever the Unicode of this Python.
    TAB, LF, and CR before LF are not hidden (formal/core/CORE.md, section 10.6)."""
    out = []
    line, start, seen = 1, 0, 0  # the line at seen, the index where it starts, the index read up to
    for m in MAYBE_HIDDEN.finditer(text):
        pos = m.start()
        c = text[pos]
        cp = ord(c)
        hidden = is_hidden(cp)  # by the table of Unicode 15.0.0, not by the Unicode of this Python
        if not hidden:
            continue
        elif c == "\r" and text.startswith("\n", pos + 1):
            continue
        n = text.count("\n", seen, pos)
        if n:
            line += n
            start = text.rfind("\n", seen, pos) + 1
        seen = pos
        out.append((line, pos - start + 1, cp))
    return out


def read_specification(path) -> str:
    """The text of the specification in the file path: its bytes decoded as UTF-8
    with the line ends as they are (a CR alone stays, and is hidden), and one byte
    order mark U+FEFF at the start dropped. UnicodeDecodeError for a file that is
    not UTF-8."""
    text = Path(path).read_bytes().decode("utf-8")
    return text[1:] if text.startswith("\ufeff") else text


class Str(str):
    """A name or string, printed as a string literal in the core AST."""


def sexp(x) -> str:
    if isinstance(x, Str):
        return '"' + x.replace("\\", "\\\\").replace('"', '\\"') + '"'
    if isinstance(x, list):
        return "(" + " ".join(sexp(y) for y in x) + ")"
    return str(x)


def pretty(x, indent: int = 0) -> str:
    flat = sexp(x)
    if len(flat) + indent <= 90 or not isinstance(x, list) or not x:
        return flat
    head = sexp(x[0])
    rest = [pretty(y, indent + 2) for y in x[1:]]
    return "(" + head + "".join("\n" + " " * (indent + 2) + r for r in rest) + ")"


def iso_seconds(text: str):
    if not ISO_UTC.fullmatch(text):
        return None
    try:
        dt = datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ")
    except ValueError:
        return None
    return calendar.timegm(dt.timetuple())


def unquote(tok: str) -> str:
    body = tok[1:-1]
    return re.sub(r'\\(u[0-9a-fA-F]{4}|.)',
                  lambda m: (chr(int(m.group(1)[1:], 16)) if m.group(1)[0] == "u"
                             else {"n": "\n", "t": "\t"}.get(m.group(1), m.group(1))),
                  body)


def same_type(ta, tb) -> bool:
    """The types of two values agree: the rule of DEFAULT(f, d) and of == and !=.
    Integer, Decimal and numeric literals are one type, numbers; a type that is
    "unknown" or None (after a rejection) agrees with any type."""
    kind = lambda y: "number" if y == "number" or y in NUMERIC else y
    return "unknown" in (ta, tb) or ta is None or tb is None or kind(ta) == kind(tb)


def kids(t: Tree):
    return [c for c in t.children if c is not None]


def subtrees(t: Tree):
    return [c for c in kids(t) if isinstance(c, Tree)]


def tokens(t: Tree):
    return [c.value for c in kids(t) if isinstance(c, Token)]


def leaves(t):
    """Every token below t, in source order."""
    if isinstance(t, Token):
        return [t.value]
    return [v for c in kids(t) for v in leaves(c)]


def literal_text(t: Tree) -> str:
    """A signed_literal as written: 5 DAYS, -10, DATETIME("..."), "EU"."""
    c = kids(t)[0]
    if isinstance(c, Tree) and c.data == "duration_literal":
        return " ".join(leaves(c))
    return "".join(leaves(c))


def constraint_text(t: Tree) -> str:
    """A zk_constraint as written, with normalised spacing."""
    toks = tokens(t)
    sub = subtrees(t)
    lits = [literal_text(x) for x in sub if x.data == "signed_literal"]
    op = [tokens(x)[0] for x in sub if x.data == "comparison_op"]
    if toks[0] == "HASH":
        salt = ident(subtrees([x for x in sub if x.data == "salt_ref"][0])[0])
        return f"HASH(self, {salt}) {op[0]} {lits[0]}"
    if "RANGE" in toks:
        return f"self IN RANGE [{lits[0]}, {lits[1]}]"
    if "SET" in toks:
        return "self IN SET {" + ", ".join(lits) + "}"
    return f"self {op[0]} {lits[0]}"


def ident(t: Tree) -> Str:
    assert t.data == "identifier"
    return Str(kids(t)[0].value)


def only(t: Tree, name: str):
    """The single subtree of t, if it is named name."""
    s = subtrees(t)
    return s[0] if len(s) == 1 and s[0].data == name and not tokens(t) else None


class Translation:
    def __init__(self):
        self.name = None
        self.metadata = []      # header lines after SPEC
        self.rejected = set()
        self.factors = {}       # factor name -> type (None if rejected)
        self.core = None        # the core AST, if accepted
        self.top = None         # the norm or handler at the top level being translated
        self.operand_type = None  # the type of the last operand read by value()
        self.all_names = set()  # every name declared with :=
        self.names = {}         # name declared so far -> (index, why it cannot be referenced)
        self.subject_names = set()
        self.dids = set()       # subjects with a DID
        self.hidden = set()     # hidden factors: ZK<T> without WITHOUT REVEALING ALL
        self.zk = []            # (factor, salts, BOUND_TO (subject, nonce) or None, SOURCE or None)
        self.declared = set()   # PROOF_SYSTEM, CURVE and CURRENCY, if declared
        self.provenance = False # PROVENANCE_REQUIRED: true
        self.oracles = set()    # subjects declared ORACLE
        self.sources = set()    # subjects named in a SOURCE clause
        self.penalties = False  # a PENALTY in a breach handler

    def reject(self, what: str):
        self.rejected.add(what)
        return None

    def string(self, tok: str):
        """The text of a string literal, its escapes expanded. A \\u escape of a
        surrogate (U+D800 to U+DFFF) is rejected: a surrogate is not a character,
        and the core AST with it could not be printed in UTF-8. Every other hidden
        character of the text, written as itself or as an escape, is rejected by
        its code point (reject_hidden), and the text is still returned, so that
        the other reasons of the translation are given beside it."""
        s = unquote(tok)
        self.reject_hidden(s, surrogates=False)
        if any(0xD800 <= ord(ch) <= 0xDFFF for ch in s):
            return self.reject("surrogate escape")
        return s

    def reject_hidden(self, text: str, surrogates: bool = True) -> bool:
        """Rejects each hidden character of text (hidden_characters) by its code
        point, "hidden character U+XXXX", a surrogate only if surrogates; True if
        one is rejected."""
        cps = {cp for _, _, cp in hidden_characters(text) if surrogates or not 0xD800 <= cp <= 0xDFFF}
        for cp in sorted(cps):
            self.reject(f"hidden character U+{cp:04X}")
        return bool(cps)

    def subject(self, t: Tree):
        """An identifier that must name a subject declared in SUBJECTS."""
        s = ident(t)
        if s not in self.subject_names:
            self.reject("undeclared subject")
        return s

    # --- declaration, subjects --------------------------------------------

    def declaration(self, t: Tree):
        key = None
        for c in kids(t):
            if isinstance(c, Token):
                if c.value in ("REPLACES", "IMPORT", "ANCHOR_MODE", "QUORUM_THRESHOLD"):
                    self.reject(c.value)
                if c.value in ("PROOF_SYSTEM", "CURVE", "CURRENCY"):
                    self.declared.add(c.value)
                if c.value in ("SPECIFICATION", "VERSION", "REPLACES", "STANDARD",
                               "JURISDICTION", "IMPORT", "PROVENANCE_REQUIRED",
                               "ANCHOR_MODE", "QUORUM_THRESHOLD", "PROOF_SYSTEM",
                               "CURVE", "CURRENCY"):
                    key = c.value
                elif key in ("CURRENCY", "CURVE") and c.type == "STRING_LITERAL":
                    self.metadata.append(f"METADATA {key} {c.value}")
                continue
            if key == "SPECIFICATION" and c.data == "identifier":
                self.name = ident(c)
            elif key == "STANDARD" and c.data == "standard_ref":
                self.metadata.append(f"METADATA STANDARD {kids(c)[0].value}")
            elif key == "JURISDICTION" and c.data == "jurisdiction_literal":
                self.metadata.append(f"METADATA JURISDICTION {kids(c)[0].value}")
            elif key == "PROVENANCE_REQUIRED" and c.data == "boolean_literal":
                self.metadata.append(f"METADATA PROVENANCE_REQUIRED {tokens(c)[0]}")
                self.provenance = tokens(c)[0] == "true"
            elif key == "PROOF_SYSTEM" and c.data == "proof_system_val":
                self.metadata.append(f"METADATA PROOF_SYSTEM {tokens(c)[0]}")

    def subjects(self, t: Tree):
        for d in subtrees(t):
            name = ident(subtrees(d)[0])
            if name in self.subject_names:
                self.reject("duplicate subject")
            self.subject_names.add(name)
            if "ORACLE" in tokens([x for x in subtrees(d) if x.data == "role_type"][0]):
                self.oracles.add(name)
            if "DID" in tokens(d):
                self.dids.add(name)
                did = kids([x for x in subtrees(d) if x.data == "did_literal"][0])[0].value
                self.metadata.append(f"METADATA DID {name} {did}")

    # --- factors and types ------------------------------------------------

    def type_expr(self, t: Tree):
        if "CONSTRAINT" in tokens(t):
            return self.reject("CONSTRAINT")
        return self.type_base(subtrees(t)[0])

    def type_base(self, t: Tree):
        if "Optional" in tokens(t):
            inner = self.type_expr(subtrees(t)[0])
            return None if inner is None else ["optional", inner]
        c = subtrees(t)[0]
        if c.data == "primitive_type":
            p = tokens(c)[0]
            if p in PRIMITIVES:
                return ["prim", PRIMITIVES[p]]
            return self.reject(f"type {p}")
        if c.data == "composite_type":
            kind = tokens(c)[0]
            if kind != "Record":
                return self.reject(f"type {kind}")
            fields = []
            ok = True
            for f in subtrees(c):
                if "DEFAULT" in tokens(f):
                    self.reject("field DEFAULT")
                    ok = False
                    continue
                fn = ident(subtrees(f)[0])
                if fn in [x[0] for x in fields]:
                    self.reject("duplicate field")
                    ok = False
                ft = self.type_expr(subtrees(f)[1])
                ok = ok and ft is not None
                fields.append([fn, ft])
            return ["record"] + fields if ok else None
        if c.data == "zk_type":
            return self.reject("nested ZK type")
        return self.reject(RULES[c.data])

    def zk_factor(self, name, z: Tree):
        """The type of a ZK<T> factor, T, and whether it is hidden. PROVES and
        BOUND_TO are metadata (TECHNICAL_REPORT.md sections 2.7 and 2.8)."""
        prim, cons = subtrees(z)
        salts = []
        for c in subtrees(cons):
            if c.data == "zk_constraint":
                self.metadata_sources.append(f"METADATA PROVES {name} {constraint_text(c)}")
                salts += [ident(subtrees(x)[0]) for x in subtrees(c) if x.data == "salt_ref"]
        toks = tokens(cons)
        vis = [tokens(x)[0] for x in subtrees(cons) if x.data == "zk_visibility"]
        if "PUBLIC_WITNESS" in toks:
            self.reject("PUBLIC_WITNESS")
        bound = None
        if "BOUND_TO" in toks:
            ids = [ident(x) for x in subtrees(cons) if x.data == "identifier"]
            bound = (ids[-2], ids[-1])
            self.metadata_sources.append(f"METADATA BOUND_TO {name} {bound[0]} {bound[1]}")
        self.zk.append([name, salts, bound, None])
        return ["prim", PRIMITIVES[tokens(prim)[0]]], vis != ["ALL"]

    def check_zk(self):
        """The semantic rules of TECHNICAL_REPORT.md section 2.8."""
        if self.zk:
            for k in ("PROOF_SYSTEM", "CURVE"):
                if k not in self.declared:
                    self.reject(f"ZK type without {k}")
        for name, salts, bound, source in self.zk:
            if bound is None and source in self.dids:
                self.reject("ZK type without BOUND_TO")
            if bound is not None and bound[0] not in self.dids:
                self.reject("BOUND_TO subject without DID")
            if bound is not None and bound[1] not in self.factors:
                self.reject("undeclared nonce")
            if any(x not in self.factors for x in salts):
                self.reject("undeclared salt")

    def check_rules(self):
        """The semantic rules of TECHNICAL_REPORT.md section 2.9."""
        if self.sources & self.oracles and not self.provenance:
            self.reject("ORACLE source without PROVENANCE_REQUIRED")
        if self.penalties and "CURRENCY" not in self.declared:
            self.reject("PENALTY without CURRENCY")

    def factor(self, t: Tree):
        name = ident(subtrees(t)[0])
        te = subtrees(t)[1]
        base = subtrees(subtrees(te)[0])[0]
        hidden = False
        if base.data == "zk_type" and "CONSTRAINT" not in tokens(te):
            ty, hidden = self.zk_factor(name, base)
        else:
            ty = self.type_expr(te)
        if hidden:
            self.hidden.add(name)
        if name in self.factors:
            self.reject("duplicate factor")
        if name in self.subject_names:
            self.reject("subject and factor with the same name")
        self.factors[name] = ty
        toks = tokens(t)
        if "CAUSED_BY" in toks:
            self.reject("CAUSED_BY")
        # The heuristic scoring layer has no formal semantics (TECHNICAL_REPORT.md
        # section 4): POLARITY, THRESHOLD and SENSITIVITY_BOUND are metadata,
        # printed in source order together with SOURCE.
        pending = None
        for c in kids(t):
            if isinstance(c, Token) and c.value in ("POLARITY", "THRESHOLD", "SENSITIVITY_BOUND"):
                pending = c.value
            elif isinstance(c, Tree) and c.data in ("polarity_val", "signed_numeric_literal") and pending:
                self.metadata_sources.append(f"METADATA {pending} {name} {''.join(tokens(c))}")
                pending = None
            elif isinstance(c, Tree) and c.data == "factor_source":
                source = self.subject(subtrees(c)[0])
                self.sources.add(source)
                self.metadata_sources.append(f"METADATA SOURCE {name} {source}")
                if self.zk and self.zk[-1][0] == name:
                    self.zk[-1][3] = source
        ages = [s for s in subtrees(t) if s.data == "duration_literal"]
        stale = [s for s in subtrees(t) if s.data == "stale_action"]
        age = ["none"]
        if stale and tokens(stale[0])[0] == "ESCALATE_TO":
            self.reject("ON_STALE ESCALATE_TO")
        elif ages and not stale:
            self.reject("MAX_AGE without ON_STALE")
        elif stale and not ages:
            self.reject("ON_STALE without MAX_AGE")
        elif ages and tokens(stale[0])[0] == "BLOCK":
            m = self.duration(ages[0])
            age = None if m is None else ["block", m]
        tag = "hidden_factor" if hidden else "factor"
        return [[tag, name, ty, age]] if ty is not None and age is not None else []

    def path_type(self, t: Tree):
        """The declared type of a factor_ref, "unknown" if a type on the way was
        rejected, or None (after a rejection) if the name is not declared."""
        names = [ident(c) for c in subtrees(t)]
        if names[0] in self.derived and names[0] not in self.factors:
            return self.derived[names[0]] if len(names) == 1 else self.reject("undeclared field")
        if names[0] not in self.factors:
            return self.reject("undeclared factor")
        if names[0] in self.hidden:
            return self.reject("ZK flow rule")
        ty = self.factors[names[0]]
        for f in names[1:]:
            while ty is not None and ty[0] == "optional":
                ty = ty[1]
            if ty is None:
                return "unknown"
            if ty[0] != "record":
                return self.reject("undeclared field")
            fields = dict((fn, ft) for fn, ft in ty[1:])
            if f not in fields:
                return self.reject("undeclared field")
            ty = fields[f]
        while ty is not None and ty[0] == "optional":
            ty = ty[1]
        return "unknown" if ty is None else ty

    def path(self, t: Tree):
        return ["path"] + [ident(c) for c in subtrees(t)]

    # --- literals, durations, deadlines ---------------------------------

    def duration(self, t: Tree):
        n = int(kids(t)[0].value)
        unit = tokens(subtrees(t)[0])[0]
        if unit in CALENDAR_UNITS:
            return self.reject("calendar unit")
        return n * UNIT_SECONDS[unit]

    def datetime(self, t: Tree):
        tok = [v for v in kids(t) if isinstance(v, Token) and v.type == "STRING_LITERAL"][0]
        text = self.string(tok.value)
        if text is None:
            return None
        s = iso_seconds(text)
        return self.reject("DATETIME not ISO-8601 UTC") if s is None else s

    def literal_value(self, t: Tree):
        c = kids(t)[0]
        if isinstance(c, Token):
            s = self.string(c.value)
            return None if s is None else ["str", Str(s)]
        if c.data == "numeric_literal":
            tok = kids(c)[0]
            if tok.type == "DECIMAL_LITERAL":
                whole, frac = tok.value.split(".")
                return ["dec", int(whole + frac), len(frac)]
            return ["int", int(tok.value)]
        if c.data == "boolean_literal":
            return ["bool", tokens(c)[0]]
        if c.data == "datetime_literal":
            s = self.datetime(c)
            return None if s is None else ["time", s]
        return self.reject("duration value")

    def deadline(self, t: Tree):
        c = subtrees(t)
        if "+" in tokens(t) or "-" in tokens(t):
            sign = 1 if "+" in tokens(t) else -1
            d = self.duration(c[1])
            base = subtrees(c[0])[0]
            if d is None:
                return None
            if base.data == "datetime_literal":
                s = self.datetime(base)
                return None if s is None else ["at", s + sign * d]
            return None if self.time_factor(base, "deadline") is None else ["factor", self.path(base), sign * d]
        c = c[0]
        if c.data == "datetime_literal":
            s = self.datetime(c)
            return None if s is None else ["at", s]
        if c.data == "duration_literal":
            d = self.duration(c)
            return None if d is None else ["after", d]
        return None if self.time_factor(c, "deadline") is None else ["factor", self.path(c), 0]

    def time_factor(self, t: Tree, what: str):
        """A factor read as a time, in a deadline or FROM: it must be a DateTime
        (time_of in TRIEL_Exec.thy reads only times, so any other value would
        reject the activation)."""
        ty = self.path_type(t)
        if ty is None:
            return None
        if ty != "unknown" and ty != ["prim", "datetime"]:
            return self.reject(f"{what} of a non-DateTime factor")
        return ty

    # --- expressions --------------------------------------------------------

    def chain(self, t: Tree, rule: str, op: str, tag: str, sub):
        parts = subtrees(t)
        if op not in tokens(t):
            return sub(parts[0])
        xs = [sub(p) for p in parts]
        if any(x is None for x in xs):
            return None
        acc = xs[0]
        for x in xs[1:]:
            acc = [tag, acc, x]
        return acc

    def cond(self, t: Tree):
        """A condition (an expr of the core) from an expr subtree."""
        c = subtrees(t)[0]
        if c.data != "implication_expr":
            return self.reject(RULES[c.data])
        return self.implication(c)

    def implication(self, t: Tree):
        p = subtrees(t)
        if "IMPLIES" not in tokens(t):
            return self.disjunction(p[0])
        a, b = self.disjunction(p[0]), self.implication(p[1])
        return None if a is None or b is None else ["implies", a, b]

    def disjunction(self, t: Tree):
        return self.chain(t, "disjunction_expr", "OR", "or", self.conjunction)

    def conjunction(self, t: Tree):
        return self.chain(t, "conjunction_expr", "AND", "and", self.negation)

    def negation(self, t: Tree):
        if "NOT" in tokens(t):
            x = self.negation(subtrees(t)[0])
            return None if x is None else ["not", x]
        return self.comparison(subtrees(t)[0])

    def comparison(self, t: Tree):
        p = subtrees(t)
        if len(p) == 1:
            return self.bool_operand(p[0])
        op = tokens(p[1])[0]
        a = self.value(p[0])
        ta = self.operand_type
        b = self.value(p[2])
        tb = self.operand_type
        if a is None or b is None:
            return None
        if op in ("==", "!="):
            if not same_type(ta, tb):
                return self.reject("comparison of different types")
            return ["eq", a, b] if op == "==" else ["not", ["eq", a, b]]
        if any(x != "number" and x not in NUMERIC and x != "unknown" for x in (ta, tb)):
            return self.reject("ordering comparison of a non-number")
        return {"<": ["lt", a, b], "<=": ["le", a, b],
                ">": ["lt", b, a], ">=": ["le", b, a]}[op]

    def primary_of(self, t: Tree):
        """The primary below an arithmetic_expr without operators, or the name of
        the operator that is there."""
        if t.data == "arithmetic_expr" and len(subtrees(t)) > 1:
            return "arithmetic"
        m = subtrees(t)[0]
        if len(subtrees(m)) > 1:
            return "arithmetic"
        u = subtrees(m)[0]
        if "-" in tokens(u):
            return ("minus", subtrees(u)[0])
        return subtrees(u)[0]

    def bool_operand(self, t: Tree):
        p = self.primary_of(t)
        if p == "arithmetic" or isinstance(p, tuple):
            return self.reject("arithmetic")
        c = kids(p)
        inner = [x for x in c if isinstance(x, Tree)]
        if not inner:
            return self.reject("non-Boolean condition")
        x = inner[0]
        if x.data == "expr":
            return self.cond(x)
        if x.data == "literal":
            b = subtrees(x)
            if b and b[0].data == "boolean_literal":
                return ["true"] if tokens(b[0])[0] == "true" else ["false"]
            return self.reject("non-Boolean condition")
        if x.data == "factor_ref":
            ty = self.path_type(x)
            if ty is None:
                return None
            if ty != "unknown" and ty != ["prim", "bool"]:
                return self.reject("non-Boolean condition")
            return ["eq", ["name", self.path(x)], ["const", ["bool", "true"]]]
        if x.data == "presence_expr":
            r = subtrees(x)[0]
            if ident(subtrees(r)[0]) in self.derived:
                return self.reject("PRESENT of a derived name")
            ty = self.path_type(r)
            if ty is None:
                return None
            if ty != "unknown" and ty[0] == "record":
                return self.reject("PRESENT of a record")
            return ["present", self.path(r)]
        if x.data == "default_expr":
            v = self.default(x)
            if v is None:
                return None
            if self.operand_type not in ("unknown", ["prim", "bool"]):
                return self.reject("non-Boolean condition")
            return ["eq", v, ["const", ["bool", "true"]]]
        return self.reject(RULES[x.data])

    def value(self, t: Tree):
        """An operand of a comparison: a factor name, a literal or DEFAULT. Its type
        is left in self.operand_type: the declared type of a name (of f for
        DEFAULT(f, d)), "number" for a numeric literal, the primitive type of any
        other literal (LITERAL_TYPES), None if it is rejected."""
        self.operand_type = None
        p = self.primary_of(t)
        if p == "arithmetic":
            return self.reject("arithmetic")
        if isinstance(p, tuple):
            q = subtrees(p[1])
            lit = q[0] if q and q[0].data == "primary" else None
            if lit is not None:
                l2 = subtrees(lit)
                if l2 and l2[0].data == "literal":
                    v = self.literal_value(l2[0])
                    if v is not None and v[0] in ("int", "dec"):
                        self.operand_type = "number"
                        return ["const", [v[0], -v[1]] + v[2:]]
            return self.reject("arithmetic")
        x = subtrees(p)[0] if subtrees(p) else None
        if x is None:
            return self.reject("non-Boolean condition")
        if x.data == "literal":
            v = self.literal_value(x)
            if v is None:
                return None
            self.operand_type = LITERAL_TYPES[v[0]]
            return ["const", v]
        if x.data == "factor_ref":
            ty = self.path_type(x)
            if ty is None:
                return None
            if ty != "unknown" and ty[0] == "record":
                return self.reject("== on a record")
            self.operand_type = ty
            return ["name", self.path(x)]
        if x.data == "expr":
            return self.reject("== on a condition")
        if x.data == "presence_expr":
            return self.reject("== on a condition")
        if x.data == "default_expr":
            return self.default(x)
        return self.reject(RULES[x.data])

    def default(self, t: Tree):
        """DEFAULT(f, d) as a value; self.operand_type is left as the type of f."""
        f, d = subtrees(t)
        if ident(subtrees(f)[0]) in self.derived:
            return self.reject("DEFAULT of a derived name")
        ty = self.path_type(f)
        if ty is None:
            return None
        if ty != "unknown" and ty[0] == "record":
            return self.reject("DEFAULT of a record")
        x = d
        for rule in ("expr", "implication_expr", "disjunction_expr", "conjunction_expr",
                     "negation_expr", "comparison_expr"):
            if x.data != rule or tokens(x) or len(subtrees(x)) != 1:
                return self.reject("DEFAULT fallback (not a value)")
            x = subtrees(x)[0]
        fb = self.value(x)
        if fb is None:
            return None
        if not same_type(ty, self.operand_type):
            return self.reject("DEFAULT fallback of another type")
        self.operand_type = ty
        return ["default", self.path(f), fb]

    # --- terms ------------------------------------------------------------

    def term_stmt(self, t: Tree, top: bool):
        return self.choice(subtrees(t)[0], top)

    def choice(self, t: Tree, top: bool):
        p = subtrees(t)
        if len(p) == 1:
            return self.parallel(p[0], top)
        return self.chain(t, "choice_expr", "OR", "or", lambda x: self.parallel(x, False))

    def parallel(self, t: Tree, top: bool):
        p = subtrees(t)
        if len(p) > 1:
            return self.reject("AND (term)")
        return self.sequence(p[0], top)

    def sequence(self, t: Tree, top: bool):
        p = subtrees(t)
        if len(p) == 1:
            return self.unless(p[0], top)
        return self.chain(t, "sequence_expr", "THEN", "then", lambda x: self.unless(x, False))

    def unless(self, t: Tree, top: bool):
        p = subtrees(t)
        if len(p) == 1:
            return self.timeout(p[0], top)
        a, c, b = self.timeout(p[0], False), self.cond(p[1]), self.timeout(p[2], False)
        return None if a is None or c is None or b is None else ["unless", a, c, b]

    def timeout(self, t: Tree, top: bool):
        p = subtrees(t)
        if top:
            self.note_top(p[0])
        if "WITHIN" not in tokens(t):
            return self.base(p[0], top, None)
        if "ELSE" in tokens(t):
            return self.fallback(p, top)
        return self.base(p[0], top, p[1])

    def fallback(self, p, top: bool):
        """s MUST a WITHIN d ELSE s2 MUST a2 [BY d2] at the top level: an
        obligation with a fallback (must_else S A DL S2 A2 DL2)."""
        if not top:
            return self.reject("WITHIN ... ELSE in a composite term")
        first = self.base(p[0], True, p[1])
        alt = self.else_obligation(p[2])
        if first is None or alt is None:
            return None
        if first[0] != "must":
            return self.reject("WITHIN (non-obligation)")
        if first[4] != ["none"]:
            return self.reject("FROM with ELSE")
        if first[3][0] == "at" and alt[3][0] == "at" and alt[3][1] <= first[3][1]:
            # Decision 27; with other deadlines the evaluator checks it at activation.
            return self.reject("ELSE deadline not after the first deadline")
        self.top = ("else", first[1])
        return ["must_else", first[1], first[2], first[3], alt[1], alt[2], alt[3]]

    def else_obligation(self, t: Tree):
        """The fallback after ELSE: an obligation without FROM."""
        c = subtrees(t)[0]
        m = subtrees(c)[0] if subtrees(c) else None
        if c.data != "matched_term" or m is None or "(" in tokens(c) or m.data != "obligation_stmt":
            return self.reject("ELSE (non-obligation)")
        if "FROM" in tokens(m):
            return self.reject("FROM in ELSE")
        return self.obligation(m, True, None)

    def base(self, t: Tree, top: bool, within):
        return self.inner(subtrees(t)[0], top, within)

    def inner(self, c: Tree, top: bool, within):
        """A matched_term or an unmatched_term."""
        if c.data == "unmatched_term":
            u = subtrees(c)[0]
            if u.data == "unmatched_trigger":
                return self.reject(RULES[u.data])
            if within is not None:
                return self.reject("WITHIN (non-obligation)")
            return self.conditional(u)
        m = subtrees(c)[0] if subtrees(c) else None
        if "(" in tokens(c):
            if within is not None:
                return self.reject("WITHIN (non-obligation)")
            return self.term_stmt(m, top)
        if m.data == "matched_condition":
            if within is not None:
                return self.reject("WITHIN (non-obligation)")
            return self.conditional(m)
        if m.data == "term_ref":
            if within is not None:
                return self.reject("WITHIN (non-obligation)")
            return self.ref(m)
        if m.data == "obligation_stmt":
            return self.obligation(m, top, within)
        if within is not None:
            return self.reject("WITHIN (non-obligation)")
        if m.data in ("permission_stmt", "prohibition_stmt"):
            s = self.subject(subtrees(m)[0])
            a = self.action(subtrees(m)[1])
            cs = subtrees(m)[2:]
            c = self.cond(cs[0]) if cs else ["true"]
            if a is None or c is None:
                return None
            return ["may" if m.data == "permission_stmt" else "must_not", s, a, c]
        if m.data == "breach_handler_stmt":
            if not top:
                # Handlers only at the top level (wf_block, decision 9).
                return self.reject("ON_BREACH in a composite term")
            return self.handler(m)
        return self.reject(RULES[m.data])

    def conditional(self, t: Tree):
        """IF/ELIF/ELSE or WHEN: the arms are read from the keywords."""
        ks = kids(t)
        arms, other, i = [], None, 0
        while i < len(ks):
            k = ks[i]
            if isinstance(k, Token) and k.value in ("IF", "ELIF", "WHEN"):
                arms.append((ks[i + 1], ks[i + 3]))
                i += 4
            elif isinstance(k, Token) and k.value == "ELSE":
                other = ks[i + 1]
                i += 2
            else:
                i += 1
        branch = lambda x: (self.base(x, False, None) if x.data == "base_term"
                            else self.inner(x, False, None))
        xs = [(self.cond(c), branch(b)) for c, b in arms]
        acc = ["skip"] if other is None else branch(other)
        if acc is None or any(c is None or b is None for c, b in xs):
            return None
        for c, b in reversed(xs):
            acc = ["if", c, b, acc]
        return acc

    def ref(self, t: Tree):
        name = ident(subtrees(t)[0])
        if name not in self.all_names:
            return self.reject("REF to an undeclared name")
        if name not in self.names:
            return self.reject("REF to a name declared later")
        k, why = self.names[name]
        return self.reject(why) if why else ["ref", k]

    def note_top(self, t: Tree):
        """Record what the top-level element is, for binding handlers: an
        obligation or prohibition with its subject, or a handler with its
        subject and whether it has a continuation-determining action. A
        parenthesised element is recorded again when its inside is reached."""
        c = subtrees(t)[0]
        m = subtrees(c)[0] if subtrees(c) else None
        if m is None or "(" in tokens(c):
            return
        if m.data in ("obligation_stmt", "prohibition_stmt"):
            self.top = (m.data, ident(subtrees(m)[0]))
        elif m.data == "breach_handler_stmt":
            conts = sum(tokens(b)[0] in CONTINUATIONS for b in subtrees(m)[1:])
            self.top = (m.data, ident(subtrees(m)[0]), conts > 0, conts)
        else:
            self.top = None

    def check_binding(self, tops):
        """The checks of wf_block (TRIEL_Breach.thy, decisions 8 and 9) and of
        the binding rules: every handler is bound to a preceding obligation or
        prohibition of its subject at the top level, at most one handler is bound
        to each, a handler has at most one continuation-determining action, a
        continuation is not bound to a prohibition, and no handler is bound to an
        obligation with a fallback (WITHIN ... ELSE)."""
        targets = set()
        for i, x in enumerate(tops):
            if x is None or x[0] != "breach_handler_stmt":
                continue
            if x[3] > 1:
                self.reject("two continuation-determining actions")
            if x[1] not in self.subject_names:
                continue  # rejected as "undeclared subject"
            bound = [j for j, y in enumerate(tops[:i]) if y is not None
                     and y[0] != "breach_handler_stmt" and y[1] == x[1]]
            if not bound:
                self.reject("ON_BREACH bound to no obligation or prohibition")
                continue
            if bound[-1] in targets:
                self.reject("two ON_BREACH bound to one norm")
            targets.add(bound[-1])
            if tops[bound[-1]][0] == "else":
                self.reject("ON_BREACH bound to WITHIN ... ELSE")
            elif x[2] and tops[bound[-1]][0] == "prohibition_stmt":
                self.reject(PROHIBITION_CONTINUATION)

    def action(self, t: Tree):
        """An action: its name, or (action NAME ARG ...) with arguments."""
        name = ident(subtrees(t)[0])
        if "(" not in tokens(t):
            return name
        args = [self.argument(e) for e in subtrees(t)[1:]]
        if any(x is None for x in args):
            return None
        return ["action", name] + args

    def argument(self, t: Tree):
        """An argument of an action: a literal, or the name of a subject or a
        factor, which is not evaluated (TECHNICAL_REPORT.md section 2.6)."""
        x = t
        for rule in ("expr", "implication_expr", "disjunction_expr", "conjunction_expr",
                     "negation_expr", "comparison_expr"):
            if x.data != rule or tokens(x) or len(subtrees(x)) != 1:
                return self.reject("action argument (not a name or literal)")
            x = subtrees(x)[0]
        p = self.primary_of(x)
        if p == "arithmetic":
            return self.reject("action argument (not a name or literal)")
        if isinstance(p, tuple):
            v = self.value(x)
            return None if v is None else v[1]
        c = subtrees(p)[0] if subtrees(p) and not tokens(p) else None
        if c is not None and c.data == "literal":
            return self.literal_value(c)
        if c is not None and c.data == "factor_ref":
            names = [ident(n) for n in subtrees(c)]
            if len(names) == 1 and names[0] in self.subject_names:
                return self.path(c)
            if names[0] not in self.factors:
                return self.reject("action argument (undeclared name)")
            if names[0] in self.hidden:
                # A hidden factor named, not read (decision 24, TECHNICAL_REPORT.md 2.7).
                return self.path(c) if len(names) == 1 else self.reject("undeclared field")
            return None if self.path_type(c) is None else self.path(c)
        return self.reject("action argument (not a name or literal)")

    def start(self, t: Tree):
        """The start of an obligation, FROM: a DATETIME or a factor."""
        c = subtrees(t)[0]
        if c.data == "datetime_literal":
            s = self.datetime(c)
            return None if s is None else ["at", s]
        return None if self.time_factor(c, "FROM") is None else ["factor", self.path(c), 0]

    def obligation(self, t: Tree, top: bool, within):
        s = self.subject(subtrees(t)[0])
        a = self.action(subtrees(t)[1])
        toks = tokens(t)
        dl = ["none"]
        if "BY" in toks:
            if within is not None:
                return self.reject("BY and WITHIN")
            dl = self.deadline([x for x in subtrees(t) if x.data == "deadline_expr"][0])
        elif within is not None:
            dl = self.deadline(within)
        if dl is not None and dl != ["none"] and not top:
            return self.reject("deadline in a composite term")
        st = ["none"]
        if "FROM" in toks:
            if not top:
                return self.reject("FROM in a composite term")
            st = self.start([x for x in subtrees(t) if x.data == "datetime_expr"][0])
        if a is None or dl is None or st is None:
            return None
        return ["must", s, a, dl, st]

    def handler(self, t: Tree):
        s = self.subject(subtrees(t)[0])
        acts = []
        ok = True
        for b in subtrees(t)[1:]:
            kw = tokens(b)[0]
            x = None
            if kw == "PENALTY":
                self.penalties = True
                x = self.penalty(b)
            elif kw == "NOTIFY":
                x = ["notify", self.subject(subtrees(b)[0])]
            elif kw == "TERMINATE":
                x = ["terminate"]
            elif kw == "CURE_BY":
                d = subtrees(subtrees(b)[0])
                if len(d) == 1 and d[0].data == "duration_literal" and len(tokens(subtrees(b)[0])) == 0:
                    k = self.duration(d[0])
                    x = None if k is None else ["cure_by", k]
                else:
                    self.reject("CURE_BY (not a duration)")
            elif kw == "ESCALATE_TO":
                x = ["escalate_to", self.subject(subtrees(b)[0])]
            ok = ok and x is not None
            acts.append(x)
        return ["on_breach", s] + acts if ok else None

    def penalty(self, b: Tree):
        """PENALTY e [CAP c]: (penalty P CAP), the amount and the cap."""
        e = self.amount_expr(subtrees(b)[0])
        cap = ["none"]
        if "CAP" in tokens(b):
            cap = self.literal_value(subtrees(b)[1])
            if cap is not None and cap[0] not in ("int", "dec"):
                cap = self.reject("CAP (not a number)")
        return None if e is None or cap is None else ["penalty", e, cap]

    def amount_expr(self, t: Tree):
        """An amount from an expr subtree: arithmetic on numbers, no condition."""
        x = t
        for rule in ("expr", "implication_expr", "disjunction_expr", "conjunction_expr",
                     "negation_expr", "comparison_expr"):
            if x.data != rule or tokens(x) or len(subtrees(x)) != 1:
                return self.reject("PENALTY of a non-number")
            x = subtrees(x)[0]
        return self.amount(x)

    def amount(self, t: Tree):
        """An amount from arithmetic_expr, mul_expr, unary_expr or primary."""
        if t.data in ("arithmetic_expr", "mul_expr"):
            parts = subtrees(t)
            ops = [k.value for k in kids(t) if isinstance(k, Token)]
            if any(op in ("/", "%") for op in ops):
                return self.reject("division in PENALTY")
            xs = [self.amount(p) for p in parts]
            if any(x is None for x in xs):
                return None
            acc = xs[0]
            for op, x in zip(ops, xs[1:]):
                acc = [{"+": "add", "-": "sub", "*": "mul"}[op], acc, x]
            return acc
        if t.data == "unary_expr":
            if "-" in tokens(t):
                x = self.amount(subtrees(t)[0])
                return None if x is None else ["neg", x]
            return self.amount(subtrees(t)[0])
        c = subtrees(t)[0]
        if "(" in tokens(t):
            return self.amount_expr(c)
        if c.data == "literal":
            v = self.literal_value(c)
            if v is not None and v[0] not in ("int", "dec"):
                return self.reject("PENALTY of a non-number")
            return None if v is None else ["val", ["const", v]]
        if c.data == "factor_ref":
            ty = self.path_type(c)
            if ty is None:
                return None
            if ty != "unknown" and ty not in NUMERIC:
                return self.reject("PENALTY of a non-number")
            return ["val", ["name", self.path(c)]]
        if c.data == "default_expr":
            v = self.default(c)
            if v is None:
                return None
            if self.operand_type not in ("unknown",) and self.operand_type not in NUMERIC:
                return self.reject("PENALTY of a non-number")
            return ["val", v]
        if c.data == "presence_expr":
            return self.reject("PENALTY of a non-number")
        return self.reject(RULES[c.data])

    # --- invariants -------------------------------------------------------

    def invariant(self, t: Tree):
        name = ident(subtrees(t)[0])
        te = [s for s in subtrees(t) if s.data == "temporal_expr"][0]
        c = subtrees(te)[0]
        if c.data != "state_invariant":
            return self.reject(RULES[c.data])
        op = tokens(c)[0]
        e = self.cond(subtrees(c)[0])
        if "WITHIN" in tokens(c):
            dl = self.deadline(subtrees(c)[1])
            return None if e is None or dl is None else ["invariant", name, ["eventually_within", e, dl]]
        return None if e is None else ["invariant", name, [op.lower(), e]]

    # --- derived factors (the block DERIVED) --------------------------------
    #
    # The block DERIVED (version 2.6, in development; CORE.md 10.6, rule 14)
    # is the list (derived DF*) of the evaluator, written after (factors ...) in
    # the order of the block, and only when the block is there. SUM, TOTAL and
    # COUNT are sum, tot and cnt; RECENT, RUNNING and OVER are recent, running
    # and over; RUNNING with RESET is since; PAST is past. WITHIN d is
    # (sliding S) and PER p OFFSET o is (calendar P O), in seconds; an action
    # of a subject is (act S ACT) and ARRIVAL f is (arrive F). A derived name is
    # not in (factors ...); a condition reads it with the type of its kind:
    # Decimal for SUM and TOTAL, Integer for COUNT, Boolean for the others, so
    # a deadline or FROM read from it is a deadline or FROM of a non-DateTime
    # factor. Rejected: a derived name declared twice ("duplicate derived
    # name"), the name of a factor or a subject, a summand or a factor of an
    # ARRIVAL or of PAST that is another derived name or a hidden factor, a
    # summand that is not a factor declared Integer or Decimal or that has
    # MAX_AGE, PAST of a factor that is not a DateTime, a calendar period of 0,
    # an offset not below its period, a reset equal to the event it resets,
    # and PRESENT or DEFAULT of a derived name.

    derived = {}         # derived name -> the type of its kind; derived_block binds a new dict
    derived_list = None  # the elements of (derived ...), when the block is there

    def derived_block(self, t: Tree, factors_block: Tree):
        """The elements of the list (derived ...), one for each declaration of the
        block, in its order; None in the place of a declaration that is rejected.
        The names and their types are recorded first, so that every condition and
        every declaration sees all of them."""
        decls = [(ident(subtrees(d)[0]), subtrees(d)[1]) for d in subtrees(t)]
        self.derived = {}
        for name, e in decls:
            if name in self.derived:
                self.reject("duplicate derived name")
            if name in self.factors:
                self.reject("derived name and factor with the same name")
            if name in self.subject_names:
                self.reject("subject and derived name with the same name")
            self.derived[name] = DERIVED_TYPES[tokens(e)[0]]
        aged = {ident(subtrees(f)[0]) for f in subtrees(factors_block) if "MAX_AGE" in tokens(f)}
        return [self.derived_decl(name, e, aged) for name, e in decls]

    def derived_decl(self, name, e: Tree, aged):
        """One element of (derived ...): the kind of e with the name (path NAME)."""
        kw = tokens(e)[0]
        parts = subtrees(e)
        y = ["path", name]
        if kw in ("SUM", "TOTAL"):
            x = self.derived_operand(parts[0])
            if x is not None and self.factors[x] is not None and self.factors[x] not in NUMERIC:
                x = self.reject("summand not Integer or Decimal")
            if x is not None and x in aged:
                x = self.reject("MAX_AGE on the summand of a sum")
            ev, w = self.derived_event(parts[1]), self.derived_window(parts[2])
            return None if x is None or ev is None or w is None else \
                [{"SUM": "sum", "TOTAL": "tot"}[kw], y, ["path", x], w, ev]
        if kw == "COUNT":
            ev, w = self.derived_event(parts[0]), self.derived_window(parts[1])
            return None if ev is None or w is None else ["cnt", y, w, ev]
        if kw == "PAST":
            x = self.derived_operand(parts[0])
            if x is not None and self.factors[x] is not None and self.factors[x] != ["prim", "datetime"]:
                x = self.reject("PAST of a non-DateTime factor")
            k = self.duration(parts[1]) if len(parts) > 1 else 0
            return None if x is None or k is None else ["past", y, ["path", x], k]
        ev, k = self.derived_event(parts[0]), self.duration(parts[1])
        if "RESET" in tokens(e):
            r = self.derived_event(parts[2])
            if ev is not None and r is not None and event_key(r) == event_key(ev):
                r = self.reject("reset equal to the event")
            return None if ev is None or k is None or r is None else ["since", y, ev, r, k]
        return None if ev is None or k is None else [kw.lower(), y, ev, k]

    def derived_operand(self, t: Tree):
        """The factor that a derived factor reads, by its name: the summand of SUM
        and TOTAL, the factor of ARRIVAL and of PAST. It is a factor declared in
        FACTORS that is not hidden; None (after a rejection) otherwise."""
        x = ident(t)
        if x in self.derived:
            return self.reject("derived factor over a derived name")
        if x not in self.factors:
            return self.reject("undeclared factor")
        if x in self.hidden:
            return self.reject("derived factor over a hidden factor")
        return x

    def derived_event(self, t: Tree):
        """An event: (act S ACT), an action of a subject matched as the action of a
        norm, or (arrive F), the arrival of the factor F."""
        if "ARRIVAL" in tokens(t):
            f = self.derived_operand(subtrees(t)[0])
            return None if f is None else ["arrive", f]
        s = self.subject(subtrees(t)[0])
        a = self.action(subtrees(t)[1])
        return None if a is None else ["act", s, a]

    def derived_window(self, t: Tree):
        """WITHIN d, (sliding S); PER p [OFFSET o], (calendar P O); in seconds."""
        ds = [self.duration(d) for d in subtrees(t)]
        if any(d is None for d in ds):
            return None
        if "WITHIN" in tokens(t):
            return ["sliding", ds[0]]
        if ds[0] == 0:
            return self.reject("calendar period of 0")
        if len(ds) > 1 and ds[1] >= ds[0]:
            return self.reject("calendar offset not below the period")
        return ["calendar", ds[0], ds[1] if len(ds) > 1 else 0]

    # --- specification ----------------------------------------------------

    def specification(self, t: Tree):
        self.metadata_sources = []
        blocks = {b.data: b for b in subtrees(t)}
        self.declaration(blocks["declaration_block"])
        self.subjects(blocks["subject_block"])
        for b in ("cross_modal_block", "modalities_block"):
            if b in blocks:
                self.reject(RULES[b])
        factors = []
        for f in subtrees(blocks["factors_block"]):
            factors += self.factor(f)
        self.check_zk()
        if "derived_block" in blocks:
            self.derived_list = self.derived_block(blocks["derived_block"], blocks["factors_block"])
        terms = []
        tops = []
        elements = [subtrees(el)[0] for el in subtrees(blocks["terms_block"])]
        self.all_names = {ident(subtrees(x)[0]) for x in elements if x.data == "named_term_decl"}
        for x in elements:
            name = None
            if x.data == "named_term_decl":
                name, x = ident(subtrees(x)[0]), subtrees(x)[1]
                if name in self.names:
                    self.reject("duplicate term name")
            self.top = None
            y = self.term_stmt(x, True)
            if name is not None:
                self.names[name] = (len(terms), referable(y))
            terms.append(y)
            tops.append(self.top)
        self.check_binding(tops)
        invs = []
        inames = set()
        for i in subtrees(blocks["invariants_block"]):
            name = ident(subtrees(i)[0])
            if name in inames:
                self.reject("duplicate invariant name")
            inames.add(name)
            invs.append(self.invariant(i))
        self.check_rules()
        self.metadata += self.metadata_sources
        if not self.rejected:
            self.core = ["spec", ["factors"] + factors, ["terms"] + terms,
                         ["invariants"] + invs]
            if self.derived_list is not None:
                self.core[2:2] = [["derived"] + self.derived_list]


# --- The block DERIVED: its rules and the types of its kinds -----------------

RULES.update({"derived_block": "core", "derived_decl": "core", "derived_expr": "core",
              "derived_event": "core", "derived_window": "core"})
# The type of a derived name, by the keyword of its kind (CORE.md 12.3, decision 8).
def event_key(e):
    """An event as the evaluator matches it (evaluator/Main.hs, act and value): an
    action without arguments is the action with none, and an Integer or Decimal
    argument is its rational value, so pay, pay(), and pay(1), pay(1.0), pay(1.00)
    are the same event."""
    if e[0] != "act":
        return tuple(e)
    a = e[2] if isinstance(e[2], list) else ["action", e[2]]
    args = tuple(("num", Fraction(x[1], 10 ** (x[2] if x[0] == "dec" else 0)))
                 if x[0] in ("int", "dec") else tuple(x) for x in a[2:])
    return ("act", e[1], a[1], args)


DERIVED_TYPES = {"SUM": ["prim", "decimal"], "TOTAL": ["prim", "decimal"], "COUNT": ["prim", "int"],
                 "RECENT": ["prim", "bool"], "RUNNING": ["prim", "bool"], "OVER": ["prim", "bool"],
                 "PAST": ["prim", "bool"]}


def referable(x):
    """Why the element x cannot be referenced with REF, or None."""
    def walk(y):
        if not isinstance(y, list) or not y:
            return None
        if y[0] == "on_breach":
            return "REF to a breach handler"
        if (y[0] == "must" and y[3] != ["none"]) or y[0] == "must_else":
            return "REF to a term with a deadline"
        if y[0] == "must" and y[4] != ["none"]:
            return "REF to a term with FROM"
        for z in y[1:]:
            w = walk(z)
            if w:
                return w
        return None
    return walk(x)


_parser = None


def parser() -> Lark:
    """The parser of the grammar, made once. A text that the grammar reads in two
    ways is a syntax error of it, TwoReadings, raised before a tree is made of one
    of the readings: the Earley parser of lark cuts a text in every way that the
    grammar allows, and with two readings it would take one and say nothing; which
    one depends on the order and the number of the parts around the place.

    Two things of the Earley parser of lark 1.3.1 are set for it, once, here:
    forest_sum_visitor, which lark calls with no argument and whose method visit it
    gives the root of the forest of the readings before it makes the tree
    (OneReading), and Set, the class of the sets of its items (Items), since lark
    drops some readings before there is a forest. Neither is part of an interface
    of lark. With another lark they could be set and never read, and two readings
    would pass in silence, so a parser without them is refused. So is a grammar
    that gives a priority to a rule or a terminal: a priority chooses between two
    readings and hides that there are two."""
    global _parser
    if _parser is None:
        made = Lark(GRAMMAR_PATH.read_text(encoding="utf-8"), start="start", parser="earley",
                    lexer="dynamic", ambiguity="resolve", keep_all_tokens=True)
        earley = getattr(made.parser, "parser", None)
        if not hasattr(earley, "forest_sum_visitor") \
                or getattr(getattr(earley, "Set", None), "__name__", None) != "OrderedSet":
            raise RuntimeError("this is not the lark that the translator is written for, lark 1.3.1: its Earley "
                               "parser has no forest_sum_visitor, or no Set that is the OrderedSet of lark, "
                               "so a text with two readings would not be found")
        if earley.forest_sum_visitor is not None:
            raise RuntimeError("the grammar gives a priority to a rule or a terminal: a priority chooses "
                               "between two readings of a text and hides that there are two")
        earley.forest_sum_visitor, earley.Set = OneReading, Items
        _parser = made  # kept only now: after a refusal the next call makes it again and raises again
    return _parser


class TwoReadings(UnexpectedInput):
    """The syntax error of a text that the grammar reads in two ways. token, a token
    of lark, is the first word or sign of the place that not every reading has; when
    the readings have the same words and only their trees differ, the first word of
    the smallest part of the text that has two trees. line and column, from 1, are
    those of the token."""

    def __init__(self, token):
        super().__init__(token)
        self.token = token
        self.line, self.column, self.pos_in_stream = token.line, token.column, token.start_pos

    def __str__(self):
        return f"line {self.line}, column {self.column}{two_readings(self)}"


class TwoNumbers(TwoReadings):
    """1,500 in a list of values: 1500 for a person, 1 and 500 for the grammar. token is
    the first number of text, the numbers and commas as they are written; after is true
    when a number and a comma stand directly before it, as before 50,000 in 1,50,000."""

    def __init__(self, token, text, after=False):
        super().__init__(token)
        self.text, self.after = text, after


def two_readings(error) -> str:
    """What the message of a syntax error says after the line and the column."""
    if isinstance(error, TwoNumbers):
        # Not 0500 for 0,500, which may be 0.5, nor 50000 for the end of 1,50,000: 1,50000 is two values.
        one = "the number without commas" if error.after or error.text[0] == "0" else error.text.replace(",", "")
        return f": {error.text} can be read in two ways: write {one}, or a space after the comma"
    return ": the text can be read in two ways" if isinstance(error, TwoReadings) else ""


def comma_directly(last, comma, number) -> bool:
    """Two numbers with a comma and nothing else between them."""
    return (comma == "," and {last.type, number.type} <= {"INTEGER_LITERAL", "DECIMAL_LITERAL"}
            and last.start_pos + len(last) == comma.start_pos == number.start_pos - 1)


def check_commas(tokens):
    """Raises TwoNumbers for the first integer that has a comma directly after it and
    then exactly three digits: 1,500, also 1,000,000 and 1,500.5. tokens are those of
    the text, in its order, without comments and white space."""
    tokens = list(tokens)
    for i, first in enumerate(tokens):
        text = str(first)
        for k in range(i, len(tokens) - 2, 2):
            last, comma, number = tokens[k:k + 3]
            if not (comma_directly(last, comma, number) and last.type == "INTEGER_LITERAL"
                    and len(number.split(".")[0]) == 3):
                break
            text += "," + number
        if text != first:
            raise TwoNumbers(first, text, i > 1 and comma_directly(*tokens[i - 2:i + 1]))


class OneReading:
    """Looks through the forest of the readings that the Earley parser has kept, and
    raises TwoReadings when a part of the text has more than one, and then when a
    person can read a number in it in two ways (check_commas).

    The forest (lark 1.3.1, lark/parsers/earley_forest.py) has three kinds of nodes,
    told here by what they have, since no part of lark is imported: a part of the
    text read as a symbol of the grammar or as the beginning of a rule, with its
    start, its end and children, its readings (it also has is_ambiguous); a reading,
    with left and right, the two parts that it is made of, each a part of the text,
    a word or None; and a word or sign, with token. A part is in the forest once
    however many readings use it, so the forest grows as the parse does, while the
    trees double with each place that has two readings: no tree is made here, and
    ambiguity="explicit", which makes them all, is not used. The walk is a loop, not
    a function that calls itself: a specification of 400 terms is deeper than the
    stack of Python."""

    def visit(self, root):
        two, seen, todo = [], {id(root)}, [root]
        while todo:
            part = todo.pop()
            readings = part.children
            if len(readings) > 1:  # kept: the smallest such parts and, of those, the ones that begin first
                if not two or self.size(part) < self.size(two[0]):
                    two = [part]
                elif self.size(part) == self.size(two[0]):
                    two.append(part)
            for reading in readings:
                for x in (reading.left, reading.right):
                    if x is not None and id(x) not in seen and not hasattr(x, "token"):
                        seen.add(id(x))
                        todo.append(x)
        if two:
            words = [[self.words(reading) for reading in part.children] for part in two]
            differ = [w[k] for readings in words for w in readings for k in w if not all(k in x for x in readings)]
            if not differ:  # the same words in every reading: the first word of the part
                text = sorted(self.words(root).values(), key=self.place)
                differ = [w for w in text if w.start_pos >= two[0].start][:1]
                # a part without a word: the word after it, or the last word, or the beginning of an empty text
                differ = differ or text[-1:] or [Token("$END", "", 0, 1, 1)]
            raise TwoReadings(min(differ, key=self.place))
        check_commas(sorted(self.words(root).values(), key=self.place))

    @staticmethod
    def size(part):
        return part.end - part.start, part.start

    @staticmethod
    def place(word):
        return word.start_pos, word.type

    @staticmethod
    def words(reading):
        """The words and signs of a reading, or of a part of the text in all its readings, each by
        its place in the text and its terminal."""
        found, seen, todo = {}, set(), [reading]
        while todo:
            node = todo.pop()
            if node is None or id(node) in seen:
                continue
            seen.add(id(node))
            if hasattr(node, "token"):
                found[node.token.start_pos, node.token.type] = node.token
            elif hasattr(node, "is_ambiguous"):
                todo += node.children
            else:
                todo += [node.left, node.right]
        return found


class Items:
    """The set of the items of the Earley parser that wait at one place of the text:
    what parser() puts in place of the OrderedSet of lark (lark/utils.py). lark makes
    such a set empty or of items, and uses add, in, a loop over it and its truth value.

    Of two equal items (the same rule, the same place in it, the same beginning) the
    set of lark keeps the first and drops the other, with what was read up to it.
    Nearly always the two have one node, and nothing is lost. They have different
    nodes when one waited while a comment was passed over and the other has read the
    words of the comment: then a reading is dropped before there is a forest, and
    neither OneReading nor ambiguity="explicit" sees that there were two. Here the two
    become one new item with a new node, whose two readings are their nodes, so
    OneReading finds it if the text is read through it. The items that were there
    are not changed: an earlier place of the text may still use them. in does the
    same, since lark does not add an item that is there: a block at the end of the
    text that is also a comment is found by it.

    In the grammar of today no text has two such items, because a comment begins only
    where no word and no sign can go on (section 12 of parser/triel.lark). The class is
    for the places that a later grammar would open."""

    def __init__(self, items=()):
        if isinstance(items, Items):
            self.items = dict(items.items)
        else:
            self.items = {}
            for item in items:
                self.add(item)

    def add(self, item):
        there = self.items.setdefault(item, item)
        if there.node is not item.node:  # compared first: nearly always it is one node
            self.items[item] = self.both(there, item)

    def __contains__(self, item):
        there = self.items.get(item)
        if there is None:
            return False
        if there.node is not item.node:
            self.items[item] = self.both(there, item)
        return True

    @staticmethod
    def both(a, b):
        """An item equal to a and b whose node has the nodes of a and of b as its readings: a itself
        when it was made here and has the node of b already, else a new item with a new node."""
        nodes, readings = [a.node], a.node.children if a.node is not None else []
        if readings and all(r.left is not None and r.right is None for r in readings):
            nodes = [r.left for r in readings]  # only a node made here has such readings
        if any(x is b.node for x in nodes):
            return a
        nodes.append(b.node)
        item, read = type(a)(a.rule, a.ptr, a.start), [x for x in nodes if x is not None]
        item.node = type(read[0])(a.s, a.start, max(x.end for x in read))
        for x in nodes:
            item.node.add_family(a.s, a.rule, a.start, x, None)
        return item

    def remove(self, item):
        del self.items[item]

    def __iter__(self):
        return iter(self.items.values())

    def __bool__(self):
        return bool(self.items)

    def __len__(self):
        return len(self.items)


def translate(source: str) -> Translation:
    """The translation of the text of a specification. The text as it is is
    checked first: a hidden character (hidden_characters) rejects it with no
    other reason, before it is parsed. Then CR LF is read as LF."""
    tr = Translation()
    if tr.reject_hidden(source):
        return tr
    tree = parser().parse(source.replace("\r\n", "\n"))
    tr.specification(subtrees(tree)[0])
    return tr


def header(tr: Translation):
    """The lines SPEC and METADATA; none for a text rejected before it is parsed."""
    return [] if tr.name is None else [f"SPEC {tr.name}"] + tr.metadata


# --- The table of hidden characters of Unicode 15.0.0 ------------------------------
#
# The set of hidden characters and their names are data of the repository: the table
# hidden_characters.txt beside this file, which tools/make_hidden_table.py writes on a
# Python with Unicode 15.0.0 (Python 3.12, the Python of CI) and parse-examples.yml
# checks (formal/core/CORE.md, section 10.6). The translator reads the table, never the
# Unicode database of the Python that runs it, so that one text has one verdict and the
# same words on every version of Python. The table also holds the canonical combining
# classes of Unicode 15.0.0 and the marks whose class differs between the versions of
# Unicode of Python 3.10 to 3.13, which the checks of NFC of the library of a host read
# (unstable_mark of parser/triel_host.py).

HIDDEN_TABLE = Path(__file__).with_name("hidden_characters.txt")
HIDDEN_UNICODE = "15.0.0"
TABLE_KINDS = ("unicode", "range", "name", "class", "unstable")


def read_hidden_table(path):
    """The table of hidden characters in the file path, as (ranges, names, classes,
    unstable): the ranges of hidden code points (first, last), inclusive, in their
    order; a dict from code point to name; a dict from code point to canonical
    combining class; the frozenset of the marks of unstable class. An empty line and
    a line that begins with # are skipped. ValueError when the line unicode is missing
    or is not HIDDEN_UNICODE, when a line is of another kind than those of TABLE_KINDS
    or is not of its form, when the ranges are not in increasing order without
    overlap (is_hidden searches them), or when there is no line unstable or one whose
    code point has no line class."""
    ranges, names, classes, unstable, versions = [], {}, {}, set(), []
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        if not line or line.startswith("#"):
            continue
        kind, _, rest = line.partition(" ")
        fields = rest.split(" ", 1) if kind == "name" else rest.split()
        if kind not in TABLE_KINDS or len(fields) != (1 if kind in ("unicode", "unstable") else 2):
            raise ValueError(f"{path}: line {number} is not a line of the table: {line!r}")
        if kind == "unicode":
            versions.append(fields[0])
        elif kind == "range":
            first, last = int(fields[0], 16), int(fields[1], 16)
            if first > last or ranges and first <= ranges[-1][1]:
                raise ValueError(f"{path}: line {number}: the ranges are not in increasing order")
            ranges.append((first, last))
        elif kind == "name":
            names[int(fields[0], 16)] = fields[1]
        elif kind == "class":
            classes[int(fields[0], 16)] = int(fields[1])
        else:
            unstable.add(int(fields[0], 16))
    if versions != [HIDDEN_UNICODE]:
        raise ValueError(f"{path}: the table is not one of Unicode {HIDDEN_UNICODE}: {versions}")
    if not unstable or not unstable <= set(classes):
        raise ValueError(f"{path}: no line unstable, or one whose code point has no line class")
    return tuple(ranges), names, classes, frozenset(unstable)


HIDDEN_RANGES, HIDDEN_NAMES, MARK_CLASSES, UNSTABLE_MARKS = read_hidden_table(HIDDEN_TABLE)


def is_hidden(cp: int) -> bool:
    """Whether the code point cp is hidden: in a range of HIDDEN_RANGES. A binary
    search written out, since bisect is not among the modules that
    tools/check_no_network.py allows."""
    low, high = 0, len(HIDDEN_RANGES)
    while low < high:
        middle = (low + high) // 2
        first, last = HIDDEN_RANGES[middle]
        if cp < first:
            high = middle
        elif cp > last:
            low = middle + 1
        else:
            return True
    return False


# --- A hidden character in a string of the data -----------------------------------
#
# The translator rejects a hidden character in the text of a specification. A string
# of the data (the value of a factor, an argument of an action) is not text of the
# specification, and the evaluator compares it code point by code point: "ev", U+200B,
# "il" is not "evil". triel check (parser/triel.py, trace_faults), the library of a
# host (parser/triel_host.py) and the gate refuse such a string where a condition reads
# it or where it is an argument of an action, with the words that hidden_fault gives.
# They never remove or replace a character.

def hidden_fault(text: str):
    """The words of the refusal of a string of the data with a hidden character,
    "has the hidden character U+200B (ZERO WIDTH SPACE) at character 3 of the
    string", or None for a string without one. The character is the first one
    that hidden_characters finds in the whole string, so that the CR of a CR LF is
    not hidden; its code in four to six upper-case hexadecimal digits, its name
    in Unicode 15.0.0 (HIDDEN_NAMES, from the table) in brackets, left out with
    them for a character that the table does not name (U+000D, or U+31EF,
    unassigned in 15.0.0); its place counted in characters (code points) from 1
    in the whole string, line ends counted too. The character itself is never in
    the words."""
    found = hidden_characters(text)
    if not found:
        return None
    line, column, cp = found[0]
    start = 0  # the index at which the line of the character starts
    for _ in range(line - 1):
        start = text.index("\n", start) + 1
    name = HIDDEN_NAMES.get(cp, "")
    return (f"has the hidden character U+{cp:04X}" + (f" ({name})" if name else "")
            + f" at character {start + column} of the string")


# --- --actions: the actions that the monitors decide ----------------------------
#
# For every pair (subject, name of the action) that a prohibition of the core
# names, in the order of first appearance: the numbers of the TERM lines of the
# top-level prohibitions of that action, each with its action as the TERM line
# prints it, and the numbers of the TERM lines of the composite terms that hold
# a prohibition of that action. A TERM number is the index of the element in
# (terms T*) plus 1, as in the report of the evaluator.

# The names of the ASCII control characters, as Haskell's show writes them.
_ASCII_NAMES = ["NUL", "SOH", "STX", "ETX", "EOT", "ENQ", "ACK", "a", "b", "t", "n", "v",
                "f", "r", "SO", "SI", "DLE", "DC1", "DC2", "DC3", "DC4", "NAK", "SYN", "ETB",
                "CAN", "EM", "SUB", "ESC", "FS", "GS", "RS", "US"]


def show_string(s: str) -> str:
    """A string as evaluator/Main.hs prints it, with Haskell's show: in quotes,
    with \\" and \\\\, a control character by its name, and a character above
    DEL by its decimal code, followed by \\& before a digit (and \\SO by \\& before H)."""
    parts = []
    for c in s:
        o = ord(c)
        if c == '"':
            parts.append('\\"')
        elif c == "\\":
            parts.append("\\\\")
        elif o == 127:
            parts.append("\\DEL")
        elif o > 127:
            parts.append(f"\\{o}")
        elif o < 32:
            parts.append("\\" + _ASCII_NAMES[o])
        else:
            parts.append(c)
    out = []
    for i, p in enumerate(parts):
        out.append(p)
        nxt = parts[i + 1][:1] if i + 1 < len(parts) else ""
        if (re.fullmatch(r"\\[0-9]+", p) and nxt.isdigit()) or (p == "\\SO" and nxt == "H"):
            out.append("\\&")
    return '"' + "".join(out) + '"'


def show_number(m: int, k: int = 0) -> str:
    """The number m / 10^k as evaluator/Main.hs prints it: in lowest terms, with
    the fewest decimal places."""
    q = Fraction(m, 10 ** k)
    n, d = q.numerator, q.denominator
    for places in range(4 * len(str(d)) + 1):
        if 10 ** places % d == 0:
            digits = str(abs(n) * (10 ** places // d))
            padded = "0" * (places + 1 - len(digits)) + digits
            whole, frac = padded[:len(padded) - places], padded[len(padded) - places:]
            return ("-" if n < 0 else "") + whole + ("." + frac if places else "")
    return f"{n}/{d}"


def show_action(a) -> str:
    """An action of the core as the TERM lines of the report print it."""
    if isinstance(a, str):
        return a

    def arg(x):
        if x[0] == "path":
            return ".".join(x[1:])
        if x[0] == "bool":
            return str(x[1])
        if x[0] == "int":
            return show_number(x[1])
        if x[0] == "dec":
            return show_number(x[1], x[2])
        if x[0] == "str":
            return show_string(x[1])
        return str(x[1])  # (time T): the seconds since the epoch

    return a[1] + ("(" + ", ".join(arg(x) for x in a[2:]) + ")" if a[2:] else "")


def trace_action(a):
    """An action of the core in the JSON form of a trace (evaluator/README.md,
    "The trace in JSON"), as the evaluator reads it there: the name for an
    action without arguments, pay or pay(), and {"name": NAME, "args": [ARG,
    ...]} otherwise. An argument that is a name (a subject, a factor, a field
    of a record, a hidden factor) is {"name": "a.b"}: the evaluator matches it
    as a name and never reads a value for it. A literal is the value as the
    specification writes it, 1 as {"int": 1} and 1.50 as {"dec": "1.50"}, which
    the evaluator compares by their value; a string is {"str": S}, a Boolean
    {"bool": B}, a DATETIME {"time": T}, T in ISO-8601 UTC."""
    if isinstance(a, str) or not a[2:]:
        return str(a if isinstance(a, str) else a[1])

    def arg(x):
        if x[0] == "path":
            return {"name": ".".join(str(n) for n in x[1:])}
        if x[0] == "bool":
            return {"bool": str(x[1]) == "true"}
        if x[0] == "int":
            return {"int": int(x[1])}
        if x[0] == "dec":  # (dec M K): M / 10^K, with K >= 1 as the translator writes it
            m, k = int(x[1]), int(x[2])
            if k < 1:
                return {"dec": f"{m * 10 ** -k}.0"}
            digits = str(abs(m)).rjust(k + 1, "0")
            return {"dec": ("-" if m < 0 else "") + digits[:-k] + "." + digits[-k:]}
        if x[0] == "str":
            return {"str": str(x[1])}
        t = datetime(1970, 1, 1) + timedelta(seconds=x[1])  # (time T): the seconds since the epoch
        return {"time": f"{t.year:04d}-{t.month:02d}-{t.day:02d}T{t.hour:02d}:{t.minute:02d}:{t.second:02d}Z"}

    return {"name": str(a[1]), "args": [arg(x) for x in a[2:]]}


def monitored_actions(core, values: bool = False):
    """The objects that --actions prints for an accepted specification; with
    values, those of --actions --values: every object has one more key,
    monitor_values, the action of each of its monitors in the JSON form of a
    trace (trace_action), and an object whose composite_prohibitions is not
    empty one more, composite_values: for each term I of composite_prohibitions
    the actions of the prohibitions of that subject and name inside term I,
    found as composite_prohibitions finds them (through REF), in that form and
    in the order of the text."""
    terms = next(x for x in core[1:] if x[0] == "terms")[1:]
    out = {}

    def pair(s, a):
        name = a if isinstance(a, str) else a[1]
        return out.setdefault((s, name), {"subject": s, "action": name, "monitors": [],
                                          "monitor_actions": {}, "composite_prohibitions": [],
                                          **({"monitor_values": {}} if values else {})})

    def inside(t, seen):
        """The prohibitions inside a composite term, through REF."""
        if t[0] == "must_not":
            yield t
        elif t[0] in ("then", "or", "and"):
            yield from inside(t[1], seen)
            yield from inside(t[2], seen)
        elif t[0] == "unless":
            yield from inside(t[1], seen)
            yield from inside(t[3], seen)
        elif t[0] == "if":
            yield from inside(t[2], seen)
            yield from inside(t[3], seen)
        elif t[0] == "ref" and t[1] not in seen:
            yield from inside(terms[t[1]], seen | {t[1]})

    for i, t in enumerate(terms, 1):
        if t[0] == "must_not":
            p = pair(t[1], t[2])
            p["monitors"].append(i)
            p["monitor_actions"][str(i)] = show_action(t[2])
            if values:
                p["monitor_values"][str(i)] = trace_action(t[2])
        elif t[0] not in ("must", "may", "must_else", "on_breach"):
            for x in inside(t, {i - 1}):
                p = pair(x[1], x[2])
                if i not in p["composite_prohibitions"]:
                    p["composite_prohibitions"].append(i)
                if values:
                    p.setdefault("composite_values", {}).setdefault(str(i), []).append(trace_action(x[2]))
    return list(out.values())


def classify(paths):
    files = []
    for p in paths:
        p = Path(p)
        files += sorted(p.rglob("*.triel")) if p.is_dir() else [p]
    out = []
    ok = True
    for f in sorted(set(files), key=lambda x: x.as_posix()):
        try:
            tr = translate(read_specification(f))
        except UnexpectedInput as e:
            ok = False
            out.append(f"{f.as_posix()}: PARSE ERROR at line {e.line}, column {e.column}{two_readings(e)}")
            continue
        except RecursionError:
            ok = False
            out.append(f"{f.as_posix()}: NESTED TOO DEEPLY")
            continue
        if tr.rejected:
            out.append(f"{f.as_posix()}: REJECTED: " + "; ".join(sorted(tr.rejected)))
        else:
            out.append(f"{f.as_posix()}: ACCEPTED")
    return out, ok


def actions_command(args) -> int:
    """--actions FILE: exit code 0 and the JSON array; 2 and the line REJECTED:
    as without flags, if the translator rejects the specification; 1 for a file
    that cannot be read or does not parse, with the message on standard error.
    With --values every element has one more key, monitor_values: for each
    monitor I of monitors, under the key "I", the action of that prohibition in
    the JSON form of a trace (trace_action); and an element whose
    composite_prohibitions is not empty has composite_values: for each term I of
    composite_prohibitions, under the key "I", the list of the actions of the
    prohibitions of its subject and name inside that term, in the same form and
    in the order of the text. A host compares them with the action it is about
    to write as the evaluator does (formal/core/CORE.md, section 10.6, rule 14):
    the same name, the same number of arguments, a name with the same name and
    a value with a value of its kind, a number by its value, so that {"int": 1}
    and {"dec": "1.0"} are equal."""
    if args.classify or len(args.paths) != 1:
        print("--actions takes one file and no other option", file=sys.stderr)
        return 1
    path = Path(args.paths[0])
    try:
        tr = translate(read_specification(path))
    except UnexpectedInput as e:
        print(f"{path}: parse error at line {e.line}, column {e.column}{two_readings(e)}", file=sys.stderr)
        return 1
    except RecursionError:
        print(f"{path}: nested too deeply", file=sys.stderr)
        return 1
    except (OSError, UnicodeDecodeError) as e:
        print(f"{path}: cannot read the file: {getattr(e, 'strerror', None) or e}", file=sys.stderr)
        return 1
    if tr.rejected:
        print("\n".join(header(tr) + ["REJECTED: " + "; ".join(sorted(tr.rejected))]))
        return 2
    objs = monitored_actions(tr.core, values=True) if getattr(args, "values", False) \
        else monitored_actions(tr.core)
    print("[\n" + ",\n".join(json.dumps(o, ensure_ascii=False) for o in objs) + "\n]" if objs else "[]")
    return 0


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__,
                                 formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--classify", action="store_true",
                    help="classify every given file (directories are searched for *.triel)")
    ap.add_argument("--actions", action="store_true",
                    help="print as JSON, for every action of a prohibition, the monitors that "
                         "decide it and the composite terms that hold a prohibition of it")
    ap.add_argument("--values", action="store_true",
                    help="with --actions: also the actions of the prohibitions in the JSON form of "
                         "a trace, under the keys monitor_values and composite_values")
    ap.add_argument("paths", nargs="+")
    args = ap.parse_args()
    if args.values and not args.actions:
        ap.error("--values is an option of --actions")
    if args.actions:
        return actions_command(args)
    if args.classify:
        out, ok = classify(args.paths)
        print("\n".join(out))
        return 0 if ok else 1
    if len(args.paths) != 1:
        ap.error("give one file, or use --classify")
    path = Path(args.paths[0])
    try:
        tr = translate(read_specification(path))
    except UnexpectedInput as e:
        print(f"{path}: parse error at line {e.line}, column {e.column}{two_readings(e)}", file=sys.stderr)
        return 1
    except RecursionError:
        print(f"{path}: nested too deeply", file=sys.stderr)
        return 1
    if header(tr):
        print("\n".join(header(tr)))
    if tr.rejected:
        print("REJECTED: " + "; ".join(sorted(tr.rejected)))
        return 2
    print(pretty(tr.core))
    return 0


if __name__ == "__main__":
    sys.exit(main())
