#!/usr/bin/env python3
"""Write the cases of examples/core/derived as lemmas of Isabelle/HOL, proved by code_simp.

    python3 tools/derived_cases_to_isabelle.py [--root DIR] [--out-dir DIR2] [--skip NAME,...]

DIR is the root of a repository (default: the repository that holds this script); only
DIR/examples/core/derived is read. Two theories are written into DIR2 (default
DIR/formal/derived_cases):

- TRIEL_Derived_Cases.thy: for every case NAME.in of the folder that has no NAME.err and
  whose name does not end in _last, except the cases given with --skip, the lemma

      lemma case_NAME: "run_xe (TABLE) (SPEC) (OBS) = [LINE, ..., LINE]"
        by code_simp

  TABLE, SPEC and OBS are the terms that evaluator/Main.hs builds from NAME.in (its
  functions derived, factor, term, invariant, entry and their helpers), written with the
  constants of formal/core; LINE is each line of NAME.expected read back to the
  constructor of the type line that the function line of Main.hs prints it from.
- No_Oracles_Cases.thy: the check that no lemma of TRIEL_Derived_Cases depends on an
  oracle, which exports no_oracles_cases.txt.

The generator stops with a message, and writes nothing, on an input or a line that it does
not support or that Main.hs rejects; it never guesses. A name (a string of the input) must
be printable ASCII without ' " and backslash, so that it is the same in the input, in the
report and in an Isabelle string literal STR ''...''. A name with a % is not supported
either: in the line of a term it ends the generator with an exception of Python or with a
message about the line, and nothing is written.
"""
import argparse
import re
import sys
from fractions import Fraction
from pathlib import Path

CASES = "examples/core/derived"
THEORY = "TRIEL_Derived_Cases"
CHECK = "No_Oracles_Cases"


class Refused(Exception):
    pass


def fail(msg):
    raise Refused(msg)


# --- Reading S-expressions, as tokenize, dropComments, parseMany and parseOne of Main.hs ---

# The characters that the generator reads outside comments: printable ASCII and the white
# space of Haskell's isSpace among ASCII. A comment (from ; to the end of the line) may hold
# any character.
SPACE = " \t\n\r\f\v"


class Sym:
    def __init__(self, s):
        self.s = s

    def __repr__(self):
        return self.s


class Str:
    def __init__(self, s):
        self.s = s

    def __repr__(self):
        return '"%s"' % self.s


def drop_comments(src, i):
    while i < len(src):
        c = src[i]
        if c == ";":
            j = src.find("\n", i)
            i = len(src) if j < 0 else j
        elif c in SPACE:
            i += 1
        elif not (" " <= c <= "~"):
            fail("unsupported character %r outside a comment at offset %d" % (c, i))
        else:
            break
    return i


def parse_many(src, i):
    xs = []
    while True:
        i = drop_comments(src, i)
        if i == len(src) or src[i] == ")":
            return xs, i
        x, i = parse_one(src, i)
        xs.append(x)


def parse_one(src, i):
    c = src[i]
    if c == "(":
        xs, i = parse_many(src, i + 1)
        if i < len(src) and src[i] == ")":
            return xs, i + 1
        fail("missing )")
    if c == '"':
        acc, i = [], i + 1
        while True:
            if i >= len(src):
                fail("unterminated string")
            c = src[i]
            if c == "\\" and i + 1 < len(src):
                e = src[i + 1]
                acc.append({"n": "\n", "t": "\t"}.get(e, e))
                i += 2
            elif c == '"':
                return Str("".join(acc)), i + 1
            else:
                acc.append(c)
                i += 1
    j = i
    while j < len(src) and src[j] not in SPACE and src[j] not in '()";':
        if not (" " <= src[j] <= "~"):
            fail("unsupported character %r in a symbol" % src[j])
        j += 1
    if j == i:
        fail("unexpected " + src[i:i + 20])
    return Sym(src[i:j]), j


def read_sexp(src):
    xs, i = parse_many(src, 0)
    if drop_comments(src, i) != len(src):
        fail("unexpected " + src[i:i + 20])
    if len(xs) != 1:
        fail("expected one S-expression, got %d" % len(xs))
    return xs[0]


# --- The terms of HOL, as Main.hs builds the values of the exported types ---------------

def is_list(x, head=None, n=None):
    return (isinstance(x, list) and (head is None or (len(x) > 0 and isinstance(x[0], Sym) and x[0].s == head))
            and (n is None or len(x) == n))


def is_sym(x, s):
    return isinstance(x, Sym) and x.s == s


def bad(what, x):
    fail("expected %s, got %s" % (what, str(x)[:80]))


def lst(items):
    return "[" + ", ".join(items) + "]"


def par(t):
    """A term as an argument of a constructor: in parentheses unless it is atomic."""
    return t if re.fullmatch(r"[A-Za-z_][\w.]*|\d+|\[.*\]|\(.*\)", t) and balanced(t) else "(" + t + ")"


def balanced(t):
    """True if the term t, which starts with ( or [, is one group from its first to its last character."""
    if t[0] not in "([":
        return True
    depth, k = 0, 0
    while k < len(t):
        if t.startswith("''", k):
            # A string literal ''...'': a name has no ', so it ends at the next ''.
            k = t.index("''", k + 2) + 2
            continue
        if t[k] in "([":
            depth += 1
        elif t[k] in ")]":
            depth -= 1
            if depth == 0 and k != len(t) - 1:
                return False
        k += 1
    return True


NAME_OK = re.compile(r"[ !#-&(-\[\]-~]*")  # printable ASCII without ' " and backslash


def hol_name(s):
    if not NAME_OK.fullmatch(s):
        fail("unsupported name %r: a name must be printable ASCII without ' \" and backslash" % s)
    return "STR ''%s''" % s


def hol_int(n):
    return str(n) if n >= 0 else "(- %d)" % -n


class Name:
    """A name: its term and its printed form."""

    def __init__(self, s):
        self.term = hol_name(s)
        self.text = s


def name(x):
    if isinstance(x, Str):
        return Name(x.s)
    bad("a name", x)


def integer(x):
    if isinstance(x, Sym) and re.fullmatch(r"-?[0-9]+", x.s):
        return int(x.s)
    bad("an integer", x)


def path(x):
    if is_list(x, "path"):
        ns = [name(n) for n in x[1:]]
        return lst(n.term for n in ns), ".".join(n.text for n in ns)
    bad("a path", x)


def number(q):
    """The printed form of the number q, as number of Main.hs."""
    q = Fraction(q)
    n, d = q.numerator, q.denominator
    places = [k for k in range(0, 4 * len(str(d)) + 1) if (10 ** k) % d == 0]
    if places:
        k = places[0]
        ds = str(abs(n) * (10 ** k // d))
        padded = "0" * (k + 1 - len(ds)) + ds
        whole, frac = padded[:len(padded) - k], padded[len(padded) - k:]
        return ("-" if n < 0 else "") + whole + ("" if k == 0 else "." + frac)
    return "%d/%d" % (n, d)


class Value:
    """An atom: its term and its printed form (atom of Main.hs)."""

    def __init__(self, term, text, num=None):
        self.term, self.text, self.num = term, text, num


def value(x):
    if is_list(x, "bool", 2) and is_sym(x[1], "true"):
        return Value("ABool True", "true")
    if is_list(x, "bool", 2) and is_sym(x[1], "false"):
        return Value("ABool False", "false")
    if is_list(x, "int", 2):
        m = integer(x[1])
        return Value("dec_atom %s 0" % hol_int(m), number(m), (m, 0))
    if is_list(x, "dec", 3):
        m = integer(x[1])
        k = integer(x[2])
        if k < 0:
            bad("a number of decimal places", x[2])
        return Value("dec_atom %s %d" % (hol_int(m), k), number(Fraction(m, 10 ** k)), (m, k))
    if is_list(x, "str", 2):
        s = name(x[1])
        return Value("AStr (%s)" % s.term, '"%s"' % s.text)
    if is_list(x, "time", 2):
        t = integer(x[1])
        return Value("ATime %s" % hol_int(t), str(t))
    bad("a value", x)


PRIMS = {"bool": "PBool", "int": "PInt", "decimal": "PDec", "string": "PStr", "datetime": "PTime"}


def ty(x):
    if is_list(x, "prim", 2) and isinstance(x[1], Sym):
        if x[1].s in PRIMS:
            return "TPrim " + PRIMS[x[1].s]
        bad("a primitive type", x[1])
    if is_list(x, "optional", 2):
        return "TOptional " + par(ty(x[1]))
    if is_list(x, "record"):
        fs = []
        for f in x[1:]:
            if not is_list(f, None, 2):
                bad("a field", f)
            fs.append("(%s, %s)" % (name(f[0]).term, ty(f[1])))
        return "TRecord " + lst(fs)
    bad("a type", x)


def vexp(x):
    if is_list(x, "const", 2):
        return "VConst " + par(value(x[1]).term)
    if is_list(x, "name", 2):
        return "VName " + path(x[1])[0]
    if is_list(x, "default", 3):
        return "VDefault %s %s" % (path(x[1])[0], par(vexp(x[2])))
    bad("a value expression", x)


EXPR2 = {"eq": ("EEq", vexp), "lt": ("ELt", vexp), "le": ("ELe", vexp),
         "and": ("EAnd", None), "or": ("EOr", None), "implies": ("EImp", None)}


def expr(x):
    if is_list(x, "true", 1):
        return "ETrue"
    if is_list(x, "false", 1):
        return "EFalse"
    if isinstance(x, list) and len(x) == 3 and isinstance(x[0], Sym) and x[0].s in EXPR2:
        c, f = EXPR2[x[0].s]
        f = f or expr
        return "%s %s %s" % (c, par(f(x[1])), par(f(x[2])))
    if is_list(x, "not", 2):
        return "ENot " + par(expr(x[1]))
    if is_list(x, "present", 2):
        return "EPresent " + path(x[1])[0]
    bad("an expression", x)


def deadline(x, after=True):
    """Main.hs deadline (after=True) or start (after=False): None or Some (the deadline)."""
    if is_list(x, "none", 1):
        return None
    if is_list(x, "at", 2):
        return "DAt " + hol_int(integer(x[1]))
    if after and is_list(x, "after", 2):
        return "DAfter " + hol_int(integer(x[1]))
    if is_list(x, "factor", 3):
        return "DFactor %s %s" % (path(x[1])[0], hol_int(integer(x[2])))
    bad("a deadline" if after else "a start (FROM)", x)


def opt(t):
    return "None" if t is None else "Some " + par(t)


class ActT:
    """An action: its term and its printed form (showAct of Main.hs)."""

    def __init__(self, term, text):
        self.term, self.text = term, text


def act(x):
    if isinstance(x, Str):
        a = Name(x.s)
        return ActT("Act (%s) []" % a.term, a.text)
    if is_list(x, "action") and len(x) >= 2:
        a = name(x[1])
        args = []
        for y in x[2:]:
            if is_list(y, "path"):
                p, t = path(y)
                args.append(("ArgName " + p, t))
            else:
                v = value(y)
                args.append(("ArgVal " + par(v.term), v.text))
        text = a.text if not args else a.text + "(" + ", ".join(t for _, t in args) + ")"
        return ActT("Act (%s) %s" % (a.term, lst(t for t, _ in args)), text)
    bad("an action", x)


PEXP2 = {"add": "PAdd", "sub": "PSub", "mul": "PMul"}


def pexp(x):
    if is_list(x, "val", 2):
        return "PVal " + par(vexp(x[1]))
    if isinstance(x, list) and len(x) == 3 and isinstance(x[0], Sym) and x[0].s in PEXP2:
        return "%s %s %s" % (PEXP2[x[0].s], par(pexp(x[1])), par(pexp(x[2])))
    if is_list(x, "neg", 2):
        return "PNeg " + par(pexp(x[1]))
    bad("an amount", x)


def cap(x):
    if is_list(x, "none", 1):
        return "None"
    v = value(x)
    if v.num is None:
        bad("a numeric cap", x)
    # Main.hs: Just q, where num_of v = Just q.
    return "num_of " + par(v.term)


def baction(x, notified):
    if is_list(x, "notify", 2):
        s = name(x[1])
        notified.append(s.text)
        return "Notify (%s)" % s.term
    if is_list(x, "penalty", 3):
        return "Penalty (Pen %s %s)" % (par(pexp(x[1])), par(cap(x[2])))
    if is_list(x, "terminate", 1):
        return "Terminate"
    if is_list(x, "cure_by", 2):
        return "CureBy " + hol_int(integer(x[1]))
    if is_list(x, "escalate_to", 2):
        s = name(x[1])
        notified.append(s.text)
        return "EscalateTo (%s)" % s.term
    bad("a breach action", x)


class Term:
    """A term of the TERMS block: its HOL term, its kind, and what a report line prints of it."""

    def __init__(self, term, kind, subject=None, action=None, other=None):
        self.term, self.kind, self.subject, self.action, self.other = term, kind, subject, action, other


def term(x, notified):
    if is_list(x, "must", 5):
        s, a = name(x[1]), act(x[2])
        return Term("SMust (%s) %s %s %s" % (s.term, par(a.term), par(opt(deadline(x[3]))), par(opt(deadline(x[4], False)))),
                    "MUST", s, a)
    if is_list(x, "must_not", 4):
        s, a = name(x[1]), act(x[2])
        return Term("SMustNot (%s) %s %s" % (s.term, par(a.term), par(expr(x[3]))), "MUST_NOT", s, a)
    if is_list(x, "may", 4):
        s, a = name(x[1]), act(x[2])
        return Term("SMay (%s) %s %s" % (s.term, par(a.term), par(expr(x[3]))), "MAY", s, a)
    for h, c in (("then", "SThen"), ("or", "SOr"), ("and", "SAnd")):
        if is_list(x, h, 3):
            return Term("%s %s %s" % (c, par(term(x[1], notified).term), par(term(x[2], notified).term)), "COMPOSITE")
    if is_list(x, "unless", 4):
        return Term("SUnless %s %s %s" % (par(term(x[1], notified).term), par(expr(x[2])), par(term(x[3], notified).term)),
                    "COMPOSITE")
    if is_list(x, "if", 4):
        return Term("SIf %s %s %s" % (par(expr(x[1])), par(term(x[2], notified).term), par(term(x[3], notified).term)),
                    "COMPOSITE")
    if is_list(x, "skip", 1):
        return Term("SSkip", "COMPOSITE")
    if is_list(x, "ref", 2):
        n = integer(x[1])
        if n < 0:
            bad("an element index", x[1])
        return Term("SRef %d" % n, "COMPOSITE")
    if is_list(x, "on_breach") and len(x) >= 2:
        s = name(x[1])
        acts = [baction(y, notified) for y in x[2:]]
        return Term("SOnBreach (%s) %s" % (s.term, lst(acts)), "ON_BREACH", s)
    if is_list(x, "must_else", 7):
        s, a = name(x[1]), act(x[2])
        d = deadline(x[3])
        if d is None:
            bad("a deadline", x[3])
        s2, a2 = name(x[4]), act(x[5])
        return Term("SMustElse (%s) %s %s (%s) %s %s" % (s.term, par(a.term), par(d), s2.term, par(a2.term),
                                                           par(opt(deadline(x[6])))),
                    "MUST_ELSE", s, a, (s2, a2))
    bad("a term", x)


def factor(x):
    if isinstance(x, list) and len(x) == 4 and (is_sym(x[0], "factor") or is_sym(x[0], "hidden_factor")):
        f, t, a = name(x[1]), ty(x[2]), x[3]
        if is_list(a, "none", 1):
            age = "None"
        elif is_list(a, "block", 2):
            age = "Some " + hol_int(integer(a[1]))
        else:
            bad("(none) or (block N)", a)
        return "Fdecl (%s) %s %s %s" % (f.term, par(t), par(age), "True" if x[0].s == "hidden_factor" else "False")
    bad("a factor", x)


def at_least(lo, what, x):
    n = integer(x)
    if n < lo:
        bad(what, x)
    return hol_int(n)


def wspec(x):
    if is_list(x, "sliding", 2):
        return "WSliding " + at_least(0, "a length of a window W >= 0", x[1])
    if is_list(x, "calendar", 3):
        return "WCalendar %s %s" % (at_least(1, "a period P >= 1", x[1]), hol_int(integer(x[2])))
    bad("a window, (sliding N) or (calendar P F)", x)


def evspec(x):
    if is_list(x, "act", 3):
        return "EvAct (%s) %s" % (name(x[1]).term, par(act(x[2]).term))
    if is_list(x, "arrive", 2):
        return "EvArrive [%s]" % name(x[1]).term
    bad("an event of a derived factor, (act NAME ACT) or (arrive NAME)", x)


def secs(x):
    return at_least(0, "a number of seconds k >= 0", x)


def dname(x):
    if is_list(x, "path", 2):
        return name(x[1])
    bad("the name of a derived factor, (path NAME)", x)


def derived(x):
    def pair(y, d):
        return y, "(%s, %s)" % (y.term, d)
    if is_list(x, "sum", 5):
        return pair(dname(x[1]), "XSum %s %s %s" % (path(x[2])[0], par(wspec(x[3])), par(evspec(x[4]))))
    if is_list(x, "tot", 5):
        return pair(dname(x[1]), "XTot %s %s %s" % (path(x[2])[0], par(wspec(x[3])), par(evspec(x[4]))))
    if is_list(x, "cnt", 4):
        return pair(dname(x[1]), "XCnt %s %s" % (par(wspec(x[2])), par(evspec(x[3]))))
    for h, c in (("recent", "XRecent"), ("running", "XRunning"), ("over", "XOver")):
        if is_list(x, h, 4):
            return pair(dname(x[1]), "%s %s %s" % (c, par(evspec(x[2])), secs(x[3])))
    if is_list(x, "since", 5):
        return pair(dname(x[1]), "XSince %s %s %s" % (par(evspec(x[2])), par(evspec(x[3])), secs(x[4])))
    if is_list(x, "past", 4):
        return pair(dname(x[1]), "XPast %s %s" % (path(x[2])[0], secs(x[3])))
    bad("a derived factor", x)


def table(ds):
    dt = [derived(d) for d in ds]
    seen = []
    for y, _ in dt:
        if y.text in seen:
            fail("the derived name %r is given twice in (derived ...)" % y.text)
        seen.append(y.text)
    return lst(t for _, t in dt)


def invariant(x):
    if is_list(x, "invariant", 3) and is_list(x[2], "eventually_within", 3):
        n, e, d = name(x[1]), expr(x[2][1]), deadline(x[2][2])
        if d is None:
            bad("a deadline", x[2][2])
        return n, "(%s, SEventuallyWithin %s %s)" % (n.term, par(e), par(d))
    if is_list(x, "invariant", 3) and isinstance(x[2], list) and len(x[2]) == 2 and isinstance(x[2][0], Sym):
        n, e = name(x[1]), expr(x[2][1])
        op = {"always": "Always", "eventually": "Eventually", "next": "Next"}.get(x[2][0].s)
        if op is None:
            bad("always, eventually, next or eventually_within", x[2][0])
        return n, "(%s, SInv (%s %s))" % (n.term, op, par(e))
    bad("an invariant", x)


def datum(x):
    if is_list(x, "record"):
        fs = []
        for f in x[1:]:
            if not is_list(f, None, 2):
                bad("a field", f)
            fs.append("(%s, %s)" % (name(f[0]).term, datum(f[1])))
        return "Nom (fmap_of_list %s)" % lst(fs)
    return "Atom " + par(value(x).term)


POL = {"must": "Must", "may": "May", "must_not": "MustNot"}


def event(x):
    if is_list(x, "act", 4) and isinstance(x[3], Sym):
        if x[3].s not in POL:
            bad("must, may or must_not", x[3])
        return "Deontic (%s) %s %s" % (name(x[1]).term, par(act(x[2]).term), POL[x[3].s])
    if is_list(x, "arrive", 2):
        return "Arrival [%s]" % name(x[1]).term
    if is_list(x, "tick", 1):
        return "Tick"
    bad("an event", x)


def entry(x):
    if is_list(x, "entry", 4) and is_list(x[3], "data"):
        t, e = hol_int(integer(x[1])), event(x[2])
        d = datum([Sym("record")] + x[3][1:])
        return "(%s, %s, %s)" % (d, t, e)
    bad("an entry", x)


class Input:
    def __init__(self, table, spec, obs, terms, invariants, notified):
        self.table, self.spec, self.obs = table, spec, obs
        self.terms, self.invariants, self.notified = terms, invariants, notified


def read_input(x):
    """input of Main.hs: (input (spec (factors ...) [(derived ...)] (terms ...) (invariants ...)) (trace ...))."""
    if not (is_list(x, "input", 3) and isinstance(x[1], list) and is_list(x[2], "trace")):
        bad("(input (spec ...) (trace ...))", x)
    sp = x[1]
    if (is_list(sp, "spec", 5) and is_list(sp[1], "factors") and is_list(sp[2], "derived")
            and is_list(sp[3], "terms") and is_list(sp[4], "invariants")):
        fs, ds, ts, iv = sp[1][1:], sp[2][1:], sp[3][1:], sp[4][1:]
    elif is_list(sp, "spec", 4) and is_list(sp[1], "factors") and is_list(sp[2], "terms") and is_list(sp[3], "invariants"):
        fs, ds, ts, iv = sp[1][1:], [], sp[2][1:], sp[3][1:]
    else:
        bad("(input (spec ...) (trace ...))", x)
    dt = table(ds)
    notified = []
    factors = [factor(f) for f in fs]
    terms = [term(t, notified) for t in ts]
    invs = [invariant(i) for i in iv]
    spec = "Spec %s %s %s" % (lst(factors), lst(t.term for t in terms), lst(t for _, t in invs))
    obs = lst(entry(e) for e in x[2][1:])
    return Input(dt, spec, obs, terms, [n for n, _ in invs], notified)


# --- Reading the report: each line back to the constructor of line that Main.hs prints ---
#
# A line is read into a value of the type line (tuples below, one per constructor); the
# term of HOL and the printed form of Main.hs are both computed from that value, and the
# printed form must be the line: a reading that Main.hs would print differently is refused.

NAT = r"(?:0|[1-9][0-9]*)"
INT = r"-?(?:0|[1-9][0-9]*)"


def read_number(text):
    """A number printed by number of Main.hs (a decimal with the fewest places, or a/b)."""
    m = re.fullmatch(r"(-?)([0-9]+)(?:\.([0-9]+))?(?:/([0-9]+))?", text)
    if not m or (m.group(3) and m.group(4)) or (m.group(4) and int(m.group(4)) == 0):
        fail("unsupported number %r in the report" % text)
    if m.group(4):
        q = Fraction(int(m.group(2)), int(m.group(4)))
    else:
        q = Fraction(int(m.group(2) + (m.group(3) or "")), 10 ** len(m.group(3) or ""))
    return -q if m.group(1) else q


def hol_rat(q):
    """A number as a term of type rat."""
    if q.denominator == 1:
        return hol_int(q.numerator)
    a = "%d / %d" % (abs(q.numerator), q.denominator)
    return "(- (%s))" % a if q < 0 else "(%s)" % a


def read_verdict(text):
    if text == "FULFILLED":
        return ("Fulfilled",)
    if text == "PENDING":
        return ("Pending",)
    m = re.fullmatch(r"BREACHED (%s)" % INT, text)
    if m:
        return ("Breached", int(m.group(1)))
    fail("unsupported verdict %r" % text)


def hol_verdict(v):
    return "(Breached %s)" % hol_int(v[1]) if v[0] == "Breached" else v[0]


def show_verdict(v):
    return "BREACHED %d" % v[1] if v[0] == "Breached" else v[0].upper()


def read_racts(words):
    """The informational actions printed after a verdict (ract of Main.hs), from a list of
    words, and the words left. A notified name is one word (the generator refuses a
    specification whose handlers name one with a space)."""
    out, k = [], 0
    while k < len(words):
        w = words[k]
        if w == "NOTIFY" and k + 1 < len(words):
            out.append(("RNotify", words[k + 1]))
            k += 2
        elif w == "PENALTY" and k + 1 < len(words) and words[k + 1] == "UNDEFINED":
            out.append(("PUndefined",))
            k += 2
        elif w == "PENALTY" and k + 2 < len(words) and words[k + 1] == "NEGATIVE":
            out.append(("PNegative", read_number(words[k + 2])))
            k += 3
        elif w == "PENALTY" and k + 1 < len(words):
            capped = k + 2 < len(words) and words[k + 2] == "CAPPED"
            out.append(("PAmount", read_number(words[k + 1]), capped))
            k += 3 if capped else 2
        else:
            break
    return out, words[k:]


def hol_ract(r):
    if r[0] == "RNotify":
        return "RNotify (%s)" % hol_name(r[1])
    if r[0] == "PUndefined":
        return "RPenalty PUndefined"
    if r[0] == "PNegative":
        return "RPenalty (PNegative %s)" % hol_rat(r[1])
    return "RPenalty (PAmount %s %s)" % (hol_rat(r[1]), "True" if r[2] else "False")


def show_ract(r):
    if r[0] == "RNotify":
        return "NOTIFY " + r[1]
    if r[0] == "PUndefined":
        return "PENALTY UNDEFINED"
    if r[0] == "PNegative":
        return "PENALTY NEGATIVE " + number(r[1])
    return "PENALTY " + number(r[1]) + (" CAPPED" if r[2] else "")


ANSWERS = {"YES": True, "NO": False, "UNKNOWN": None}
TRUTHS = {"T": True, "F": False, "U": None}


def hol_bopt(b):
    return "None" if b is None else "(Some %s)" % ("True" if b else "False")


def show_answer(b):
    return "UNKNOWN" if b is None else ("YES" if b else "NO")


def show_truth(b):
    return "U" if b is None else ("T" if b else "F")


def hol_topt(t):
    return "None" if t is None else "(Some %s)" % hol_int(t)


def show_topt(t):
    return "NONE" if t is None else str(t)


def read_topt(text):
    return None if text == "NONE" else int(text)


def read_line(text, inp):
    """The value of type line that the function line of Main.hs prints as text."""
    m = re.fullmatch(r"TIME ORDER REJECTED ENTRY (%s)" % NAT, text)
    if m:
        return ("LTimeOrder", int(m.group(1)))
    m = re.fullmatch(r"(ACTIVATION|BLOCK) (OK|REJECTED)", text)
    if m:
        return ("LActivation" if m.group(1) == "ACTIVATION" else "LBlock", m.group(2) == "OK")
    if text == "TYPES OK":
        return ("LTypes", None)
    m = re.fullmatch(r"TYPES ILL-TYPED ENTRY (%s) FACTOR (.*)" % NAT, text)
    if m:
        return ("LTypes", (int(m.group(1)), m.group(2)))
    m = re.fullmatch(r"INVARIANT (.*) : ([TFU])", text)
    if m:
        return ("LInvariant", m.group(1), TRUTHS[m.group(2)])
    m = re.fullmatch(r"MONITOR (%s) :((?: ENTRY [0-9]+ (?:BLOCK|ALLOW))+| NO ACTION)" % NAT, text)
    if m:
        ds = [] if m.group(2) == " NO ACTION" else re.findall(r" ENTRY ([0-9]+) (BLOCK|ALLOW)", m.group(2))
        return ("LMonitor", int(m.group(1)), [(int(j), b == "BLOCK") for j, b in ds])
    m = re.fullmatch(r"TERM (%s) (MUST_NOT|MUST|MAY|ON_BREACH|COMPOSITE) (.*)" % NAT, text)
    if m:
        return read_term_line(int(m.group(1)), m.group(2), m.group(3), text, inp)
    fail("unsupported line %r" % text)


def read_term_line(i, kind, rest, text, inp):
    """A TERM line. Its subject and action (and those of the fallback) are those of the term i
    of the specification, counted from 1; the line is refused unless it prints them."""
    if not 1 <= i <= len(inp.terms):
        fail("the line %r names the term %d; the specification has %d terms" % (text, i, len(inp.terms)))
    t = inp.terms[i - 1]
    want = {"MUST_NOT": ["MUST_NOT"], "MUST": ["MUST", "MUST_ELSE"], "MAY": ["MAY"], "ON_BREACH": ["ON_BREACH"],
            "COMPOSITE": ["COMPOSITE"]}[kind]
    if t.kind not in want:
        fail("the line %r is a %s line, but the term %d of the specification is a %s term" % (text, kind, i, t.kind))
    if t.kind == "COMPOSITE":
        m = re.fullmatch(r": DONE (YES|NO|UNKNOWN) INTERRUPTED (YES|NO|UNKNOWN) VIOLATED (YES|NO|UNKNOWN) STATUS "
                         r"(?:(VIOLATED|INTERRUPTED|DONE) ENTRY (%s)|(OPEN)|(UNKNOWN))" % NAT, rest)
        if not m:
            fail("unsupported line %r" % text)
        st = (("CAt", m.group(4).capitalize(), int(m.group(5))) if m.group(4)
              else ("COpen",) if m.group(6) else ("CUnknown",))
        return ("LComposite", i, ANSWERS[m.group(1)], ANSWERS[m.group(2)], ANSWERS[m.group(3)], st)
    if t.kind == "ON_BREACH":
        m = re.fullmatch(r"(.*) : (?:BOUND (%s)|(UNBOUND))" % NAT, rest)
        if not m:
            fail("unsupported line %r" % text)
        return ("LOnBreach", i, t.subject, None if m.group(3) else int(m.group(2)))
    if t.kind == "MAY":
        m = re.fullmatch(r"(.*) : (FULFILLED|PENDING|BREACHED %s)" % INT, rest)
        if not m:
            fail("unsupported line %r" % text)
        return ("LMay", i, t.subject, t.action, read_verdict(m.group(2)))
    if t.kind == "MUST_NOT":
        m = re.fullmatch(r"(.*?) : (FULFILLED|PENDING|BREACHED %s)((?: .*)?)" % INT, rest)
        if not m:
            fail("unsupported line %r" % text)
        acts, left = read_racts(m.group(3).split(" ")[1:])
        if left:
            fail("unsupported actions %r in the line %r" % (" ".join(left), text))
        return ("LMustNot", i, t.subject, t.action, read_verdict(m.group(2)), acts)
    if t.kind == "MUST_ELSE":
        m = re.fullmatch(r"(.*) DEADLINE (NONE|%s) ELSE (.*) DEADLINE (NONE|%s) : (FULFILLED|PENDING)" % (INT, INT), rest)
        if not m:
            # ELSE V prints the verdict of the fallback but not its time (elseStatus of Main.hs).
            fail("unsupported line %r: an ELSE status does not print the time of the fallback" % text)
        st = ("EFulfilled",) if m.group(5) == "FULFILLED" else ("EPending",)
        return ("LMustElse", i, t.subject, t.action, read_topt(m.group(2)), t.other[0], t.other[1],
                read_topt(m.group(4)), st)
    # MUST: the actions of the handler are printed only after BREACHED.
    m = re.fullmatch(r"(.*) DEADLINE (NONE|%s) : BREACHED (%s) (.*)" % (INT, INT), rest)
    if not m:
        fail("unsupported line %r: the actions of a MUST line are printed only when it is breached" % text)
    acts, left = read_racts(m.group(4).split(" "))
    if left == ["CLOSED"]:
        c = ("NoContinuation",)
    elif left == ["TERMINATED"]:
        c = ("Terminated",)
    elif len(left) >= 2 and left[0] == "CURE":
        c = ("Cure", read_verdict(" ".join(left[1:])))
    elif len(left) >= 3 and left[0] == "ESCALATED":
        c = ("Escalated", left[1], read_verdict(" ".join(left[2:])))
    else:
        fail("unsupported line %r" % text)
    return ("LMust", i, t.subject, t.action, read_topt(m.group(2)), ("SBreached", int(m.group(3)), c), acts)


def hol_line(x):
    c = x[0]
    if c in ("LTimeOrder",):
        return "LTimeOrder %d" % x[1]
    if c in ("LActivation", "LBlock"):
        return "%s %s" % (c, "True" if x[1] else "False")
    if c == "LTypes":
        return "LTypes None" if x[1] is None else "LTypes (Some (%d, %s))" % (x[1][0], hol_name(x[1][1]))
    if c == "LInvariant":
        return "LInvariant (%s) %s" % (hol_name(x[1]), hol_bopt(x[2]))
    if c == "LMonitor":
        return "LMonitor %d %s" % (x[1], lst("(%d, %s)" % (j, "True" if b else "False") for j, b in x[2]))
    if c == "LComposite":
        st = x[5]
        sts = "(CAt %s %d)" % (st[1], st[2]) if st[0] == "CAt" else st[0]
        return "LComposite %d %s %s %s %s" % (x[1], hol_bopt(x[2]), hol_bopt(x[3]), hol_bopt(x[4]), sts)
    if c == "LOnBreach":
        return "LOnBreach %d (%s) %s" % (x[1], x[2].term, "None" if x[3] is None else "(Some %d)" % x[3])
    sa = "%d (%s) (%s)" % (x[1], x[2].term, x[3].term)
    if c == "LMay":
        return "LMay %s %s" % (sa, hol_verdict(x[4]))
    if c == "LMustNot":
        return "LMustNot %s %s %s" % (sa, hol_verdict(x[4]), lst(hol_ract(r) for r in x[5]))
    if c == "LMustElse":
        return "LMustElse %s %s (%s) (%s) %s %s" % (sa, hol_topt(x[4]), x[5].term, x[6].term, hol_topt(x[7]), x[8][0])
    st, acts = x[5], x[6]
    k = st[2]
    if k[0] == "Cure":
        cont = "(Cure %s)" % hol_verdict(k[1])
    elif k[0] == "Escalated":
        cont = "(Escalated (%s) %s)" % (hol_name(k[1]), hol_verdict(k[2]))
    else:
        cont = k[0]
    return "LMust %s %s (SBreached %s %s) %s" % (sa, hol_topt(x[4]), hol_int(st[1]), cont, lst(hol_ract(r) for r in acts))


def show_line(x):
    """The printed form of the line x, as line of Main.hs."""
    c = x[0]
    if c == "LTimeOrder":
        return "TIME ORDER REJECTED ENTRY %d" % x[1]
    if c == "LActivation":
        return "ACTIVATION " + ("OK" if x[1] else "REJECTED")
    if c == "LBlock":
        return "BLOCK " + ("OK" if x[1] else "REJECTED")
    if c == "LTypes":
        return "TYPES OK" if x[1] is None else "TYPES ILL-TYPED ENTRY %d FACTOR %s" % x[1]
    if c == "LInvariant":
        return "INVARIANT %s : %s" % (x[1], show_truth(x[2]))
    if c == "LMonitor":
        return "MONITOR %d :" % x[1] + ("".join(" ENTRY %d %s" % (j, "BLOCK" if b else "ALLOW") for j, b in x[2])
                                         if x[2] else " NO ACTION")
    if c == "LComposite":
        st = x[5]
        sts = "%s ENTRY %d" % (st[1].upper(), st[2]) if st[0] == "CAt" else {"COpen": "OPEN", "CUnknown": "UNKNOWN"}[st[0]]
        return "TERM %d COMPOSITE : DONE %s INTERRUPTED %s VIOLATED %s STATUS %s" % (
            x[1], show_answer(x[2]), show_answer(x[3]), show_answer(x[4]), sts)
    if c == "LOnBreach":
        return "TERM %d ON_BREACH %s : %s" % (x[1], x[2].text, "UNBOUND" if x[3] is None else "BOUND %d" % x[3])
    sa = "%d %s %s %s" % (x[1], "%s", x[2].text, x[3].text)
    if c == "LMay":
        return "TERM " + sa % "MAY" + " : " + show_verdict(x[4])
    if c == "LMustNot":
        return "TERM " + sa % "MUST_NOT" + " : " + show_verdict(x[4]) + "".join(" " + show_ract(r) for r in x[5])
    if c == "LMustElse":
        return "TERM " + sa % "MUST" + " DEADLINE %s ELSE %s %s DEADLINE %s : %s" % (
            show_topt(x[4]), x[5].text, x[6].text, show_topt(x[7]), {"EFulfilled": "FULFILLED", "EPending": "PENDING"}[x[8][0]])
    st, acts = x[5], x[6]
    k = st[2]
    if k[0] == "Cure":
        cont = "CURE " + show_verdict(k[1])
    elif k[0] == "Escalated":
        cont = "ESCALATED %s %s" % (k[1], show_verdict(k[2]))
    else:
        cont = {"NoContinuation": "CLOSED", "Terminated": "TERMINATED"}[k[0]]
    return "TERM " + sa % "MUST" + " DEADLINE %s : BREACHED %d%s %s" % (
        show_topt(x[4]), st[1], "".join(" " + show_ract(r) for r in acts), cont)


def report_line(text, inp):
    """The term of HOL of a line of the report, read back and checked: the line must be
    exactly what Main.hs prints from the value read."""
    x = read_line(text, inp)
    printed = show_line(x)
    if printed != text:
        fail("the line %r is read as a value that Main.hs prints as %r" % (text, printed))
    return hol_line(x)


# --- The theories --------------------------------------------------------------------------

def cases(folder):
    return sorted(p.stem for p in folder.glob("*.in")
                  if not (folder / (p.stem + ".err")).exists() and not p.stem.endswith("_last"))


def lemma(folder, name):
    try:
        src = (folder / (name + ".in")).read_text(encoding="utf-8")
        inp = read_input(read_sexp(src))
        for n in inp.notified:
            if " " in n:
                fail("the name %r of a handler has a space: a report line that prints it cannot be read back" % n)
        exp = (folder / (name + ".expected")).read_text(encoding="utf-8")
        if not exp.endswith("\n") or "\r" in exp:
            fail("the report does not end with a newline or has a carriage return")
        lines = []
        for text in exp[:-1].split("\n"):
            lines.append(report_line(text, inp))
    except Refused as e:
        raise Refused("%s: %s" % (name, e))
    return 'lemma case_%s: "run_xe (%s) (%s) (%s) = %s"\n  by code_simp\n' % (name, inp.table, inp.spec, inp.obs, lst(lines))


HEADER = """(*  Title:      TRIEL_Derived_Cases.thy
    Purpose:    The cases of examples/core/derived that the evaluator does not reject and
                that are not run with --last, proved in the logic: for each, run_xe of
                formal/core/TRIEL_Derived_Exec.thy gives the expected report.
    SPDX-License-Identifier: Apache-2.0

Written by tools/derived_cases_to_isabelle.py from examples/core/derived; do not edit it,
run the generator again. For each case NAME, the lemma case_NAME states

  run_xe TABLE SPEC OBS = LINES

where TABLE, SPEC and OBS are the terms that evaluator/Main.hs builds from NAME.in, and
LINES the lines of NAME.expected, each the term of type line that Main.hs prints as that
line. Each lemma is proved by code_simp: by rewriting with the code equations, in the
logic, without the code generator and without an oracle (No_Oracles_Cases.thy checks it).
The code equations are those of formal/core and of HOL, with the equations of the equality
of string literals of Literal_Equal.thy (written by hand), without which code_simp does
not decide the comparison of two equal names.

Skipped cases: %s
*)

theory TRIEL_Derived_Cases
  imports Literal_Equal
begin

"""


def theory(folder, names, skip, others):
    out = [HEADER % (", ".join(skip) if skip else "none")]
    last = [n for n in others if n.endswith("_last")]
    err = [n for n in others if not n.endswith("_last")]
    why = []
    for n in last:
        why.append("The case %s has no lemma: it is run with --last, and its last line, LAST ENTRY J : ..., "
                   "is printed by evaluator/Main.hs, which selects it from the lines computed by run_xe; it is "
                   "not a line of run_xe." % n)
    if err:
        why.append("The cases %s have no lemma: the evaluator rejects their input before it calls run_xe "
                   "(each has a file NAME.err)." % ", ".join(err))
    if skip:
        why.append("The cases %s are left out: their lemma did not finish within 20 minutes "
                   "(research/check26i)." % ", ".join(skip))
    if why:
        out.append("text \\<open>%s\\<close>\n\n" % wrap(" ".join(why)))
    for n in names:
        out.append("text \\<open>The case %s.in of examples/core/derived, with the report %s.expected.\\<close>\n\n"
                   % (n, n))
        out.append(lemma(folder, n) + "\n")
    out.append("end\n")
    return "".join(out)


def wrap(s, width=90):
    lines, cur = [], ""
    for w in s.split(" "):
        if cur and len(cur) + 1 + len(w) > width:
            lines.append(cur)
            cur = w
        else:
            cur = (cur + " " + w) if cur else w
    lines.append(cur)
    return "\n  ".join(lines)


CHECK_TEXT = """(*  Title:      No_Oracles_Cases.thy
    Purpose:    No lemma of TRIEL_Derived_Cases depends on an oracle.
    SPDX-License-Identifier: Apache-2.0

Written by tools/derived_cases_to_isabelle.py with TRIEL_Derived_Cases.thy; do not edit it.
The ML block below takes the lemmas of the list, which are the lemmas case_NAME of
TRIEL_Derived_Cases.thy. The build fails if the named facts that the theory
TRIEL_Derived_Cases introduces itself are not exactly these lemmas, or if a theorem of one
of them depends on an oracle (an unfinished proof, or a result of evaluation by the code
generator, as by eval, is one). It fails too if the theory Literal_Equal has no named fact,
or if one of its named facts (the code equations that the lemmas use) depends on an
oracle. One line per lemma and their number are exported to output/no_oracles_cases.txt.
Run, from the root of the repository:

  isabelle build -e -v -d formal/core -D formal/derived_cases
*)

theory No_Oracles_Cases
  imports TRIEL_Derived_Cases
begin

ML \\<open>
local
  val lemmas = [
%s
  ]

  fun ancestor name =
    (case filter (fn t => Context.theory_long_name t = name) (Theory.ancestors_of \\<^theory>) of
      [t] => t
    | _ => error ("No theory " ^ name ^ " among the ancestors of No_Oracles_Cases"))

  (* The named facts introduced by a theory itself, without concealed ones. *)
  fun own_facts thy =
    Facts.dest_static false (map Global_Theory.facts_of (Theory.parents_of thy))
      (Global_Theory.facts_of thy)
    |> map #1 |> sort_strings

  val theory_name = "TRIEL_Derived_Cases.TRIEL_Derived_Cases"
  val thy = ancestor theory_name
  val own = own_facts thy
  val qualify = prefix (Long_Name.base_name theory_name ^ ".")
  val listed = sort_strings (map qualify lemmas)
  val _ =
    if own = listed then ()
    else error ("The named facts of " ^ theory_name ^ " are not the lemmas of the list: " ^
      commas own ^ " / " ^ commas listed)

  fun oracle_names oracles = distinct (op =) (map (fn ((oracle, _), _) => oracle) oracles)

  val bad =
    lemmas |> map_filter (fn name =>
      (case oracle_names (Thm_Deps.all_oracles (Global_Theory.get_thms thy (qualify name))) of
        [] => NONE
      | oracles => SOME ("Lemma " ^ name ^ " depends on an oracle: " ^ commas oracles)))
  val _ =
    if null bad then ()
    else error (cat_lines ("Lemmas of TRIEL_Derived_Cases that depend on an oracle:" :: bad))

  (* The code equations of Literal_Equal: every named fact of the theory, without oracles. *)
  val literal_thy = ancestor "TRIEL_Derived_Cases.Literal_Equal"
  val literal_facts = own_facts literal_thy
  val _ = if null literal_facts then error "Literal_Equal has no named fact" else ()
  val literal_bad =
    literal_facts |> map_filter (fn name =>
      (case oracle_names (Thm_Deps.all_oracles (Global_Theory.get_thms literal_thy name)) of
        [] => NONE
      | oracles => SOME ("Fact " ^ name ^ " depends on an oracle: " ^ commas oracles)))
  val _ =
    if null literal_bad then ()
    else error (cat_lines ("Facts of Literal_Equal that depend on an oracle:" :: literal_bad))

  val text =
    cat_lines (map (fn name => name ^ ": without oracles") lemmas) ^
    "\\nLemmas without oracles: " ^ string_of_int (length lemmas) ^ "\\n"
in
  val _ = writeln text
  val _ = Export.export \\<^theory> (Path.binding0 (Path.basic "no_oracles_cases.txt")) [XML.Text text]
end
\\<close>

end
"""


def check_theory(names):
    return CHECK_TEXT % ",\n".join('    "case_%s"' % n for n in names)


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--root", default=str(Path(__file__).resolve().parents[1]))
    ap.add_argument("--out-dir")
    ap.add_argument("--skip", default="")
    a = ap.parse_args(argv)
    folder = Path(a.root, CASES)
    out = Path(a.out_dir) if a.out_dir else Path(a.root, "formal/derived_cases")
    all_cases = cases(folder)
    skip = [s.strip() for s in a.skip.split(",") if s.strip()]
    unknown = [s for s in skip if s not in all_cases]
    if unknown:
        print("derived_cases_to_isabelle: --skip names %s, not a case of %s" % (", ".join(unknown), CASES),
              file=sys.stderr)
        return 1
    if len(set(skip)) != len(skip):
        print("derived_cases_to_isabelle: --skip names a case twice", file=sys.stderr)
        return 1
    names = [n for n in all_cases if n not in skip]
    others = sorted(p.stem for p in folder.glob("*.in") if p.stem not in all_cases)
    try:
        thy = theory(folder, names, sorted(skip, key=all_cases.index), others)
    except Refused as e:
        print("derived_cases_to_isabelle: %s" % e, file=sys.stderr)
        return 1
    out.mkdir(parents=True, exist_ok=True)
    (out / (THEORY + ".thy")).write_text(thy, encoding="utf-8", newline="\n")
    (out / (CHECK + ".thy")).write_text(check_theory(names), encoding="utf-8", newline="\n")
    return 0


if __name__ == "__main__":
    sys.exit(main())
