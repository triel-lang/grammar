"""
triel_lang: the command triel, the library of a host (triel_host) and the
evaluator exported from formal/core, installed as one Python package
(packaging/README.md of the repository).

The package keeps the layout of the repository, so that the programs of
parser/ run unchanged:

  triel_lang/parser/          triel.py, triel_eval.py, triel_to_core.py,
                              triel_host.py, triel.lark, hidden_characters.txt
                              (the table of hidden characters that
                              triel_to_core.py reads): byte for byte the files
                              of the commit named in PROVENANCE.json
  triel_lang/evaluator/       triel-eval, built in CI from the exported code
  triel_lang/PROVENANCE.json  the record of the build; its presence marks the
                              installed layout (parser/triel_eval.py, installed)

The command triel (the console script triel = triel_lang:main):

  triel check SPEC TRACE [--json] [--last] [--evaluator PATH] [--core FILE]
                              as python3 parser/triel.py check
  triel actions SPEC          as python3 parser/triel_to_core.py --actions SPEC
  triel provenance [--verify] the record of the build, and the binary that
                              triel check runs; --verify checks every installed
                              file against the record

The library of a host: import triel_lang puts triel_lang/parser on sys.path,
so that import triel_host follows (or triel_lang.triel_host).
"""
import hashlib
import json
import os
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
PARSER = HERE / "parser"
PROVENANCE = HERE / "PROVENANCE.json"

if str(PARSER) not in sys.path:
    sys.path.insert(0, str(PARSER))


def __getattr__(name):
    if name == "triel_host":
        import triel_host
        return triel_host
    raise AttributeError(name)


def provenance() -> dict:
    return json.loads(PROVENANCE.read_text(encoding="utf-8"))


def installed_files():
    """Every file under triel_lang/ but PROVENANCE.json, relative to it. The
    bytecode that Python writes (__pycache__/*.pyc) is not a shipped file and
    is left out."""
    out = set()
    for p in HERE.rglob("*"):
        rel = p.relative_to(HERE).as_posix()
        if p.is_dir() or rel == "PROVENANCE.json":
            continue
        if p.parent.name == "__pycache__" and p.suffix == ".pyc":
            continue
        out.add(rel)
    return out


def verify() -> list:
    """The differences between the installed files and PROVENANCE.json: a file
    changed, a file removed, a file that the record does not list. An integrity
    check of the installation, not a proof of how CI built the files."""
    prov = provenance()
    files = prov.get("files") or {}
    bad = []
    if prov.get("evaluator_sha256") != files.get(prov.get("evaluator")):
        bad.append(f"evaluator_sha256 is not the sha256 of {prov.get('evaluator')} in the record")
    for rel, digest in sorted(files.items()):
        p = HERE / rel
        if not p.is_file():
            bad.append(f"removed: {rel}")
        elif hashlib.sha256(p.read_bytes()).hexdigest() != digest:
            bad.append(f"changed: {rel}")
    for rel in sorted(installed_files() - set(files)):
        bad.append(f"not in the record: {rel}")
    return bad


def evaluator_of(argv) -> str:
    """The binary that triel check runs: --evaluator, else TRIEL_EVALUATOR,
    else the shipped binary (parser/triel_eval.py, default_evaluator)."""
    for i, x in enumerate(argv):
        if x == "--evaluator" and i + 1 < len(argv):
            return argv[i + 1]
        if x.startswith("--evaluator="):
            return x.split("=", 1)[1]
    return os.environ.get("TRIEL_EVALUATOR") or str(HERE / "evaluator" / "triel-eval")


def provenance_command(argv) -> int:
    if any(x not in ("--verify",) for x in argv):
        print("usage: triel provenance [--verify]", file=sys.stderr)
        return 2
    prov = provenance()
    print(json.dumps(prov, indent=1, sort_keys=True))
    ev = evaluator_of([])
    shipped = str(HERE / "evaluator" / "triel-eval")
    print(f"triel check runs {ev}" + ("" if ev == shipped else
                                     f" (TRIEL_EVALUATOR), not the shipped binary {shipped}"))
    if "--verify" not in argv:
        return 0
    bad = verify()
    for x in bad:
        print(f"triel provenance: {x}", file=sys.stderr)
    if bad:
        return 1
    print(f"triel provenance: the {len(prov['files'])} files are those of the record")
    return 0


def main(argv=None) -> int:
    argv = sys.argv[1:] if argv is None else list(argv)
    if argv[:1] == ["provenance"]:
        return provenance_command(argv[1:])
    import triel
    return triel.main(argv)
