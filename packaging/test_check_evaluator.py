"""Tests of check_evaluator.py licences: where the licence texts of the wheel come from
when a site does not answer (CI: the job parse of parse-examples.yml).

Run from the root of the repository:
  python3 -m pytest -q packaging/test_check_evaluator.py

No test uses the network: urlopen of urllib is a table of answers, and the archives
are made here. The list of the archives and of the texts, licence_sources.json, is
read only to check that every text of it has an address on GitHub.
"""
import hashlib
import http.client
import io
import json
import sys
import tarfile
from pathlib import Path

import pytest

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import check_evaluator  # noqa: E402

MUSL, GCC = "https://musl.example/releases/musl-1.2.5.tar.gz", "https://gcc.example/gcc-13.2.0.tar.xz"
TEXTS = {"musl-1.2.5/COPYRIGHT": b"the text of musl\n", "gcc-13.2.0/COPYING3": b"the text of gcc\n",
         "gcc-13.2.0/COPYING.RUNTIME": b"the exception of gcc\n"}
FILES = {"musl-1.2.5/COPYRIGHT": "licenses/musl.txt", "gcc-13.2.0/COPYING3": "licenses/gcc.txt",
         "gcc-13.2.0/COPYING.RUNTIME": "licenses/gcc-runtime.txt"}


def sha(b):
    return hashlib.sha256(b).hexdigest()


def archive(top, mode):
    out = io.BytesIO()
    with tarfile.open(fileobj=out, mode=mode) as tar:
        for name, text in TEXTS.items():
            if name.startswith(top + "/"):
                info = tarfile.TarInfo(name)
                info.size = len(text)
                tar.addfile(info, io.BytesIO(text))
    return out.getvalue()


ARCHIVES = {MUSL: archive("musl-1.2.5", "w:gz"), GCC: archive("gcc-13.2.0", "w:xz")}


def on_github(member):
    top, rest = member.split("/", 1)
    return check_evaluator.AT_TAG[top] + rest


class Sites:
    """The answers of urlopen: bytes, or an exception to raise; an address that is not
    in the table does not answer. asked is every address that was asked for, in order."""

    def __init__(self, answers):
        self.answers, self.asked = answers, []

    def open(self, url, timeout):
        self.asked.append(url)
        answer = self.answers.get(url, OSError(101, "Network is unreachable"))
        if isinstance(answer, list):
            answer = answer.pop(0)
        return Answer(answer)


class Answer(io.BytesIO):
    def __init__(self, answer):
        super().__init__(b"" if isinstance(answer, Exception) else answer)
        self.answer = answer

    def read(self, *a):
        if isinstance(self.answer, Exception):
            raise self.answer
        return super().read(*a)


@pytest.fixture
def run(tmp_path, monkeypatch, capsys):
    """run(answers) -> (exit code, the texts written, standard output, standard error, the addresses asked)"""
    sources = tmp_path / "sources.json"
    sources.write_text(json.dumps({"sources": {u: sha(b) for u, b in ARCHIVES.items()}, "texts": {
        FILES[m]: {"member": m, "sha256": sha(t)} for m, t in TEXTS.items()}}), encoding="utf-8")

    def go(answers):
        sites = Sites(answers)
        monkeypatch.setattr(check_evaluator.urllib.request, "urlopen", sites.open)
        monkeypatch.setattr(check_evaluator.time, "sleep", lambda seconds: None)
        code = check_evaluator.main(["licences", str(sources), str(tmp_path / "out")])
        text = capsys.readouterr()
        written = {str(p.relative_to(tmp_path / "out")): p.read_bytes()
                   for p in (tmp_path / "out").rglob("*") if p.is_file()}
        return code, written, text.out, text.err, sites.asked
    return go


ALL = {FILES[m]: t for m, t in TEXTS.items()}
LINES = {f"LICENSE_SHA256 {f} {sha(t)}" for f, t in ALL.items()}


def test_every_site_answers_and_github_is_not_asked(run):
    code, written, out, _, asked = run(dict(ARCHIVES))
    assert (code, written, asked) == (0, ALL, [MUSL, GCC])
    assert set(out.splitlines()) == LINES | {"check_evaluator.py licences: ok"}


@pytest.mark.parametrize("silent", [MUSL, GCC])
def test_a_site_that_does_not_answer_and_the_same_texts_from_github(run, silent):
    top = silent.rsplit("/", 1)[-1].split(".tar")[0]
    members = [m for m in TEXTS if m.startswith(top + "/")]
    answers = {u: b for u, b in ARCHIVES.items() if u != silent}
    code, written, out, err, asked = run(answers | {on_github(m): TEXTS[m] for m in members})
    assert (code, written) == (0, ALL) and set(out.splitlines()) >= LINES
    assert asked.count(silent) == 5 and [u for u in asked if u not in ARCHIVES] == [on_github(m) for m in members]
    assert f"{silent}: not downloaded; its licence texts are taken from {check_evaluator.AT_TAG[top]}" in err


def test_another_text_from_github_is_refused_and_not_written(run):
    member = "musl-1.2.5/COPYRIGHT"
    code, written, out, err, _ = run({GCC: ARCHIVES[GCC], on_github(member): b"another text\n"})
    assert code == 1 and FILES[member] not in written and FILES[member] not in out
    assert f"{FILES[member]} ({on_github(member)}): sha256 {sha(b'another text' + bytes([10]))}, not {sha(TEXTS[member])}" in err


def test_both_sites_silent_exit_1_with_both_names(run):
    code, written, _, err, asked = run({MUSL: ARCHIVES[MUSL]})
    first = on_github("gcc-13.2.0/COPYING3")
    assert code == 1 and set(written) == {"licenses/musl.txt"}
    assert f"check_evaluator.py licences: {GCC}: not downloaded; {first}: not downloaded" in err
    assert asked == [MUSL] + [GCC] * 5 + [first] * 5  # the second text of the same silent site is not waited for


def test_an_archive_with_another_sha256_is_refused_and_github_is_not_asked(run):
    code, written, _, err, asked = run({MUSL: b"not the archive", GCC: ARCHIVES[GCC]})
    assert code == 1 and "licenses/musl.txt" not in written and asked == [MUSL, GCC]
    assert f"{MUSL}: sha256 {sha(b'not the archive')}, not {sha(ARCHIVES[MUSL])}" in err


def test_an_answer_that_is_cut_is_asked_for_again(run):
    cut = http.client.IncompleteRead(b"the beg", 99)
    code, written, _, err, asked = run({MUSL: [cut, OSError("reset"), ARCHIVES[MUSL]], GCC: ARCHIVES[GCC]})
    assert (code, written, asked) == (0, ALL, [MUSL] * 3 + [GCC])
    assert f"{MUSL}: IncompleteRead" in err and "try 1 of 5" in err


def test_every_text_of_the_list_has_an_address_on_github():
    source = json.loads((HERE / "licence_sources.json").read_text(encoding="utf-8"))
    tops = {t["member"].split("/", 1)[0] for t in source["texts"].values()}
    names = {u.rsplit("/", 1)[-1].split(".tar")[0].replace("-src", "") for u in source["sources"]}
    assert tops == names == set(check_evaluator.AT_TAG)
    assert all(u.startswith("https://raw.githubusercontent.com/") and u.endswith("/")
               for u in check_evaluator.AT_TAG.values())
