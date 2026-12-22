#!/usr/bin/env python3
"""
Builds the wheel of the package triel (import package triel_lang) from the
commit HEAD of the clone and the evaluator built in Alpine Linux.

Usage, from the root of the clone:
    python3 packaging/build_wheel.py --from DIR --out DIR
    python3 packaging/build_wheel.py --local --evaluator BIN --out DIR

--from DIR is the artifact of the job evaluator-alpine of release.yml:
DIR/evaluator/triel-eval, and in DIR/alpine-out/ the files pins, bindist.txt,
apk.txt and licenses/ (packaging/build_in_alpine.sh, check_evaluator.py).

--local builds a wheel before CI, from an evaluator built on this machine: its
version is 0.1.0+local, and bindist, bindist_sha256, alpine_image,
alpine_packages and ci_run are null in PROVENANCE.json; it has no licence
texts of the components. Such a wheel is never a release.

Every file of the repository that the wheel ships (SHIPPED) is written from
git show HEAD:PATH, never from the working tree, and the build is refused when
one of them differs in the working tree from HEAD. The wheel
triel-VERSION-py3-none-manylinux_2_17_x86_64.whl holds, at its root:

  triel_lang/__init__.py          packaging/triel_lang/__init__.py, the launcher
  triel_lang/parser/              triel.py, triel_eval.py, triel_to_core.py,
                                  triel_host.py, triel.lark, hidden_characters.txt
                                  of parser/ (the last, the table of hidden
                                  characters that triel_to_core.py reads)
  triel_lang/evaluator/triel-eval the binary, executable
  triel_lang/LICENSE-APACHE, NOTICE, THIRD_PARTY_NOTICES
  triel_lang/licenses/            the licence texts of the components
  triel_lang/PROVENANCE.json      the record below
  triel-VERSION.dist-info/        METADATA, WHEEL, entry_points.txt, RECORD

PROVENANCE.json has the keys commit, exported_code_sha256 and main_hs_sha256
(of evaluator/generated/TRIEL.hs and evaluator/Main.hs at HEAD), evaluator and
evaluator_sha256, bindist and bindist_sha256, alpine_image, alpine_packages,
ci_run (the URL of the run, from GITHUB_SERVER_URL, GITHUB_REPOSITORY and
GITHUB_RUN_ID) and files (every file under triel_lang/ but PROVENANCE.json,
with its sha256).

Prints the path and the sha256 of the wheel. Exit code 0, or 1 with the reason.
Only the Python standard library and git are needed.
"""
import argparse
import base64
import hashlib
import json
import os
import re
import subprocess
import sys
import zipfile
from pathlib import Path

NAME = "triel"
VERSION = "0.1.0"
TAG = "py3-none-manylinux_2_17_x86_64"
# repository file -> file of the wheel
SHIPPED = {**{f"parser/{f}": f"triel_lang/parser/{f}" for f in
              ("triel.py", "triel_eval.py",
               "triel_to_core.py", "triel_host.py", "triel.lark", "hidden_characters.txt")},
           "packaging/triel_lang/__init__.py": "triel_lang/__init__.py",
           "packaging/THIRD_PARTY_NOTICES": "triel_lang/THIRD_PARTY_NOTICES",
           "LICENSE-APACHE": "triel_lang/LICENSE-APACHE", "NOTICE": "triel_lang/NOTICE"}
REQUIRES = ["lark==1.3.1"]
SCRIPTS = {"triel": "triel_lang:main"}
PACKAGES = ("musl-dev", "gcc", "binutils")
SUMMARY = "TRIEL: triel check, the library of a host, and the evaluator exported from Isabelle/HOL"
# a fixed time for every member of the zip: the same files give the same wheel
DATE = (1980, 1, 1, 0, 0, 0)


class Refused(Exception):
    pass


def sha(b: bytes) -> str:
    return hashlib.sha256(b).hexdigest()


def git(*args, text=True):
    r = subprocess.run(["git"] + list(args), capture_output=True, text=text)
    if r.returncode:
        raise Refused(f"git {' '.join(args)}: {r.stderr if text else r.stderr.decode(errors='replace')}")
    return r.stdout


def committed(path) -> bytes:
    return git("show", f"HEAD:{path}", text=False)


def record_hash(b: bytes) -> str:
    return "sha256=" + base64.urlsafe_b64encode(hashlib.sha256(b).digest()).rstrip(b"=").decode()


def shipped_files() -> dict:
    """The files of SHIPPED as committed at HEAD; refused when the working tree
    differs from HEAD in one of them."""
    out, dirty = {}, []
    for repo_path, wheel_path in SHIPPED.items():
        b = committed(repo_path)
        try:
            if Path(repo_path).read_bytes() != b:
                dirty.append(repo_path)
        except OSError:
            dirty.append(repo_path)
        out[wheel_path] = b
    if dirty:
        raise Refused(f"the working tree differs from HEAD in shipped files: {', '.join(dirty)}")
    return out


def from_artifact(folder: Path):
    """The binary, the licence texts and the record of the build in Alpine."""
    a = folder / "alpine-out"
    exe = (folder / "evaluator" / "triel-eval").read_bytes()
    pins = dict(x.split("=", 1) for x in (a / "pins").read_text(encoding="utf-8").splitlines() if "=" in x)
    digest, bindist = (a / "bindist.txt").read_text(encoding="utf-8").split()
    if (bindist, digest) != (pins.get("GHC_BINDIST"), pins.get("GHC_BINDIST_SHA256")):
        raise Refused(f"the bindist built with, {bindist} {digest}, is not the pin of {a / 'pins'}")
    packages = {}
    for x in (a / "apk.txt").read_text(encoding="utf-8").split():
        m = re.fullmatch(r"(\S+?)-([0-9]\S*)", x)
        if m and m.group(1) in PACKAGES:
            packages[m.group(1)] = x
    if sorted(packages) != sorted(PACKAGES):
        raise Refused(f"apk.txt gives the versions of {sorted(packages)}, not of {list(PACKAGES)}")
    texts = {f"triel_lang/licenses/{p.name}": p.read_bytes() for p in sorted((a / "licenses").iterdir())}
    rec = {"bindist": bindist, "bindist_sha256": digest, "alpine_image": pins.get("ALPINE_IMAGE") or None,
           "alpine_packages": {k: packages[k] for k in PACKAGES}}
    return exe, texts, rec


def ci_run():
    if not os.environ.get("GITHUB_RUN_ID"):
        return None
    return (f"{os.environ.get('GITHUB_SERVER_URL', 'https://github.com')}/{os.environ['GITHUB_REPOSITORY']}"
            f"/actions/runs/{os.environ['GITHUB_RUN_ID']}")


def build(out: Path, exe: bytes, texts: dict, rec: dict, version: str, run) -> Path:
    files = shipped_files()
    files.update(texts)
    files["triel_lang/evaluator/triel-eval"] = exe
    prov = {"commit": git("rev-parse", "HEAD").strip(),
            "exported_code_sha256": sha(committed("evaluator/generated/TRIEL.hs")),
            "main_hs_sha256": sha(committed("evaluator/Main.hs")),
            "evaluator": "evaluator/triel-eval", "evaluator_sha256": sha(exe),
            "bindist": rec["bindist"], "bindist_sha256": rec["bindist_sha256"],
            "alpine_image": rec["alpine_image"], "alpine_packages": rec["alpine_packages"],
            "ci_run": run,
            "files": {k[len("triel_lang/"):]: sha(v) for k, v in sorted(files.items())}}
    files["triel_lang/PROVENANCE.json"] = (json.dumps(prov, indent=1, sort_keys=True) + "\n").encode()
    di = f"{NAME}-{version}.dist-info"
    meta = [f"Metadata-Version: 2.1", f"Name: {NAME}", f"Version: {version}", f"Summary: {SUMMARY}",
            "License: Apache-2.0", "Requires-Python: >=3.10"] + [f"Requires-Dist: {r}" for r in REQUIRES]
    files[f"{di}/METADATA"] = ("\n".join(meta) + "\n").encode()
    files[f"{di}/WHEEL"] = ("Wheel-Version: 1.0\nGenerator: packaging/build_wheel.py\n"
                            f"Root-Is-Purelib: false\nTag: {TAG}\n").encode()
    files[f"{di}/entry_points.txt"] = ("[console_scripts]\n" +
                                       "".join(f"{k} = {v}\n" for k, v in SCRIPTS.items())).encode()
    record = "".join(f"{n},{record_hash(b)},{len(b)}\n" for n, b in files.items()) + f"{di}/RECORD,,\n"
    files[f"{di}/RECORD"] = record.encode()
    out.mkdir(parents=True, exist_ok=True)
    path = out / f"{NAME}-{version}-{TAG}.whl"
    with zipfile.ZipFile(path, "w", zipfile.ZIP_DEFLATED) as z:
        for n, b in files.items():
            zi = zipfile.ZipInfo(n, DATE)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = (0o100755 if n == "triel_lang/evaluator/triel-eval" else 0o100644) << 16
            z.writestr(zi, b)
    return path


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--from", dest="artifact", help="the artifact of the job evaluator-alpine")
    ap.add_argument("--local", action="store_true", help="a wheel 0.1.0+local before CI, never a release")
    ap.add_argument("--evaluator", help="with --local: the evaluator binary")
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    if bool(a.local) == bool(a.artifact) or bool(a.local) != bool(a.evaluator):
        ap.error("give --from DIR, or --local with --evaluator BIN")
    try:
        if a.local:
            exe = Path(a.evaluator).read_bytes()
            texts, rec = {}, {"bindist": None, "bindist_sha256": None, "alpine_image": None,
                              "alpine_packages": None}
            path = build(Path(a.out), exe, texts, rec, VERSION + "+local", None)
        else:
            exe, texts, rec = from_artifact(Path(a.artifact))
            path = build(Path(a.out), exe, texts, rec, VERSION, ci_run())
    except (Refused, OSError, ValueError) as e:
        print(f"build_wheel.py: refused: {e}", file=sys.stderr)
        return 1
    print(f"{path} {sha(path.read_bytes())}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
