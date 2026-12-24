"""Tests of the generator of the lemmas of formal/derived_cases (CI: the job parse of
parse-examples.yml).

Run from the root of the repository:
  python3 -m pytest -q tools/test_derived_cases_to_isabelle.py

A name with a % is a name as any other: the lines of the report are printed with it, and the
generator reads them back. A generator that puts the text of a term into a format of Python
fails here.
"""
import sys
from pathlib import Path

import pytest

REPO = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO / "tools"))
import derived_cases_to_isabelle as generator  # noqa: E402

CASE = "empty_table"


def run(tmp_path, old, new):
    """The exit code and the theory written for the case, with old replaced by new in its input and in its report."""
    folder = tmp_path / generator.CASES
    folder.mkdir(parents=True)
    for ending in (".in", ".expected"):
        text = (REPO / generator.CASES / (CASE + ending)).read_text(encoding="utf-8")
        assert ending == ".expected" or old in text
        (folder / (CASE + ending)).write_text(text.replace(old, new), encoding="utf-8")
    code = generator.main(["--root", str(tmp_path), "--out-dir", str(tmp_path / "out")])
    written = tmp_path / "out" / (generator.THEORY + ".thy")
    return code, written.read_text(encoding="utf-8") if written.exists() else None


@pytest.mark.parametrize("name", ["seller", "deliver_goods", "ship_unsealed", "buyer", "seal_checked"])
@pytest.mark.parametrize("sign", ["%", "%%", "%s", "%d"])
def test_a_name_with_a_percent_sign(tmp_path, name, sign):
    _, plain = run(tmp_path / "plain", name, name)
    code, theory = run(tmp_path / "sign", name, name[:2] + sign + name[2:])
    assert code == 0 and theory == plain.replace(name, name[:2] + sign + name[2:])


def test_a_name_with_a_quote_is_refused(tmp_path, capsys):
    assert run(tmp_path, "seller", "sel'ler") == (1, None)
    assert "unsupported name" in capsys.readouterr().err
