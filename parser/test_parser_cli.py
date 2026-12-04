"""Tests of the command line of triel_parser.py with --check-ambiguity.

Run from the repository root:  python3 -m pytest parser/test_parser_cli.py

The grammar of TRIEL has no ambiguous input left (test_ambiguity.py), so these
tests make an ambiguous node another way: they point triel_parser.GRAMMAR_PATH
at a small grammar of their own, an expression grammar in which "1+1+1" has two
parse trees, (1+1)+1 and 1+(1+1), and then call main() as the command line does.
"""
import sys
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).parent))
import triel_parser  # noqa: E402

AMBIGUOUS_GRAMMAR = """
start: e
e: e "+" e
 | "1"
%ignore " "
"""
LAST = "One or more files have more than one parse tree under TRIEL-grammar-v2_5-core.ebnf."


def run_main(monkeypatch, capsys, tmp_path, *texts):
    grammar = tmp_path / "ambiguous.lark"
    grammar.write_text(AMBIGUOUS_GRAMMAR, encoding="utf-8")
    monkeypatch.setattr(triel_parser, "GRAMMAR_PATH", grammar)
    files = []
    for i, text in enumerate(texts):
        f = tmp_path / f"f{i}.txt"
        f.write_text(text, encoding="utf-8")
        files.append(str(f))
    monkeypatch.setattr(sys, "argv", ["triel_parser.py", "--check-ambiguity"] + files)
    code = triel_parser.main()
    lines = [x for x in capsys.readouterr().out.splitlines() if x.strip()]
    return code, lines


@pytest.mark.parametrize("texts", [["1+1+1"], ["1", "1+1+1", "1+1"]])
def test_check_ambiguity_exits_1_on_an_ambiguous_node(monkeypatch, capsys, tmp_path, texts):
    """Every file parses and one has an ambiguous node: exit 1, a warning for that file only,
    without the codes of earlier audits, and the last line says so."""
    code, lines = run_main(monkeypatch, capsys, tmp_path, *texts)
    assert code == 1, lines
    assert lines[-1] == LAST, lines
    warnings = [x for x in lines if "WARNING" in x]
    assert len(warnings) == 1 and "D-" not in warnings[0], lines
