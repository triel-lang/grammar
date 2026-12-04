#!/usr/bin/env python3
"""
Reference parser for TRIEL v2.5, built from the published EBNF
(TRIEL-grammar-v2_5-core.ebnf, github.com/triel-lang/grammar).

Usage:
    python3 triel_parser.py FILE.triel [FILE2.triel ...]
    python3 triel_parser.py --check-ambiguity FILE.triel [FILE2.triel ...]
        # also fails when a file has an ambiguous node in its parse tree

Exit code is 0 iff every given file parses successfully and, with
--check-ambiguity, no file has an ambiguous node (an _ambig node of the tree
built with ambiguity="explicit"); otherwise 1. The number of such nodes is
reported for each file, and is not the number of derivations, which
test_ambiguity.py counts. This is meant to be run in CI against
examples/*.triel so a grammar change or a new example that doesn't actually
conform can never be merged silently again.
"""
import sys
import argparse
from pathlib import Path

from lark import Lark, UnexpectedInput
from lark.exceptions import UnexpectedCharacters, UnexpectedToken

GRAMMAR_PATH = Path(__file__).parent / "triel.lark"


def build_parser(ambiguity: str = "resolve") -> Lark:
    grammar_text = GRAMMAR_PATH.read_text(encoding="utf-8")
    return Lark(
        grammar_text,
        start="start",
        parser="earley",
        lexer="dynamic",
        ambiguity=ambiguity,
    )


def count_ambig_nodes(tree) -> int:
    """Count _ambig nodes in a tree parsed with ambiguity='explicit'."""
    count = 0
    for node in tree.iter_subtrees():
        if node.data == "_ambig":
            count += 1
    return count


def check_file(path: Path, check_ambiguity: bool) -> tuple:
    """(whether the file parses, whether it has an ambiguous node)."""
    source = path.read_text(encoding="utf-8")
    ok = True
    ambiguous = False

    parser = build_parser(ambiguity="resolve")
    try:
        parser.parse(source)
        print(f"OK      {path}")
    except UnexpectedInput as e:
        ok = False
        print(f"FAIL    {path}")
        print(f"        {type(e).__name__} at line {e.line}, column {e.column}")
        context = e.get_context(source, span=60).replace("\n", "\n        ")
        print(f"        {context}")

    if ok and check_ambiguity:
        amb_parser = build_parser(ambiguity="explicit")
        tree = amb_parser.parse(source)
        n = count_ambig_nodes(tree)
        if n:
            ambiguous = True
            print(f"        WARNING: {n} ambiguous parse node(s) in this file "
                  f"— the grammar admits more than one parse tree for this "
                  f"input.")

    return ok, ambiguous


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("files", nargs="+", type=Path)
    ap.add_argument("--check-ambiguity", action="store_true",
                     help="Also report, and fail with exit code 1, when the input "
                          "has more than one valid parse tree under the current "
                          "grammar.")
    args = ap.parse_args()

    all_ok = True
    any_ambiguous = False
    for path in args.files:
        ok, ambiguous = check_file(path, args.check_ambiguity)
        all_ok = all_ok and ok
        any_ambiguous = any_ambiguous or ambiguous

    if not all_ok:
        print("\nOne or more files did not parse against "
              "TRIEL-grammar-v2_5-core.ebnf.")
        return 1
    if any_ambiguous:
        print("\nOne or more files have more than one parse tree under "
              "TRIEL-grammar-v2_5-core.ebnf.")
        return 1
    print(f"\nAll {len(args.files)} file(s) parsed successfully.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
