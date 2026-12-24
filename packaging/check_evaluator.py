#!/usr/bin/env python3
"""
The checks of the evaluator binary built in Alpine Linux, of its link trace and
of the licence texts of its components (the job evaluator-alpine of
.github/workflows/release.yml, packaging/README.md).

Usage:
    python3 packaging/check_evaluator.py static BIN
    python3 packaging/check_evaluator.py no-gmp BIN
    python3 packaging/check_evaluator.py no-glibc BIN
    python3 packaging/check_evaluator.py link-map TRACE
    python3 packaging/check_evaluator.py owners OWNERS APK
    python3 packaging/check_evaluator.py licences SOURCES OUTDIR

static    BIN is an ELF64 x86-64 file with no program interpreter (PT_INTERP)
          and no DT_NEEDED entry: it loads nothing at run time.
no-gmp    BIN holds none of the marks of GMP (__gmpz, GHC.Num.Backend.GMP,
          GNU MP).
no-glibc  BIN holds none of the marks of glibc (GLIBC_, GNU C Library, glibc).
link-map  TRACE is the standard output and standard error of ghc with
          -optl-Wl,--trace. GHC's progress lines "[k of n] Compiling|Linking
          ..." are skipped; every other line must be a path of an object or an
          archive. The names, normalised (ghc_N.o for GHC's temporary objects),
          are exactly the 21 names of EXPECTED, each in the folder of its
          component.
owners    OWNERS holds lines "PATH PACKAGE-VERSION" (apk info --who-owns) and
          APK lines "NAME-VERSION" (apk info -v); prints them as the lines
          OWNER PATH PACKAGE-VERSION and APK NAME-VERSION, and checks that each
          file of OWNED belongs to its package and that APK names exactly
          musl-dev, gcc and binutils.
licences  Downloads each archive of SOURCES (packaging/licence_sources.json),
          checks its sha256, extracts each licence text, writes it to
          OUTDIR/FILE and prints LICENSE_SHA256 FILE SHA256; every archive and
          every text must have its sha256 of SOURCES. When an archive cannot be
          downloaded, its texts are downloaded from GitHub (AT_TAG), each with
          the same sha256; an archive with another sha256 is a failure.

Exit code: 0 if the check passes, 1 if it fails (with the reasons on standard
error), 2 on a usage error. Only the Python standard library is needed.
"""
import hashlib
import http.client
import io
import json
import posixpath
import re
import struct
import sys
import tarfile
import time
import urllib.request
from pathlib import Path

GHC = "GHC runtime system and libraries rts, ghc-prim, ghc-bignum, base"
LIBFFI = "libffi 3.4.6, bundled with GHC as libCffi"
MUSL = "musl libc 1.2.5"
GCC = "GCC runtime library libgcc, libgcc_eh, crtbeginT.o, crtend.o"
TRIEL = "TRIEL evaluator and parser"
# The normalised names of the link trace of the evaluator, and the component of
# each (the link trace measured in CI, in the pinned Alpine image).
EXPECTED = {"libHSrts-1.0.2.a": GHC, "libHSghc-prim-0.10.0.a": GHC, "libHSghc-bignum-1.3.a": GHC,
            "libHSbase-4.18.3.0.a": GHC, "libCffi.a": LIBFFI,
            "libc.a": MUSL, "libm.a": MUSL, "libpthread.a": MUSL, "librt.a": MUSL, "libdl.a": MUSL,
            "crt1.o": MUSL, "crti.o": MUSL, "crtn.o": MUSL, "libssp_nonshared.a": MUSL,
            "libgcc.a": GCC, "libgcc_eh.a": GCC, "crtbeginT.o": GCC, "crtend.o": GCC,
            "Main.o": TRIEL, "TRIEL.o": TRIEL, "ghc_N.o": TRIEL}
# The folder of each component: musl's files stand directly in /usr/lib/, the
# others anywhere below their folder; the objects of TRIEL anywhere.
FOLDERS = {GHC: "/opt/ghc/lib/", LIBFFI: "/opt/ghc/lib/", MUSL: "/usr/lib/",
           GCC: "/usr/lib/gcc/x86_64-alpine-linux-musl/"}
# The Alpine package that owns each file.
OWNED = {"libc.a": "musl-dev", "libssp_nonshared.a": "musl-dev", "libgcc.a": "gcc", "libgcc_eh.a": "gcc",
         "crtbeginT.o": "gcc"}
PACKAGES = ("musl-dev", "gcc", "binutils")
GMP_MARKS = (b"__gmpz", b"GHC.Num.Backend.GMP", b"GNU MP")
GLIBC_MARKS = (b"GLIBC_", b"GNU C Library", b"glibc")
# Where licences finds the texts of a component when the site of its archive does
# not answer: the repository of the component on GitHub at the tag of the version,
# and for musl, whose own repository is not there, the copy of musl 1.2.5 in the
# repository of Zig. The address decides nothing: a text is taken by its sha256.
AT_TAG = {"ghc-9.6.7": "https://raw.githubusercontent.com/ghc/ghc/ghc-9.6.7-release/",
          "musl-1.2.5": "https://raw.githubusercontent.com/ziglang/zig/0.13.0/lib/libc/musl/",
          "libffi-3.4.6": "https://raw.githubusercontent.com/libffi/libffi/v3.4.6/",
          "gcc-13.2.0": "https://raw.githubusercontent.com/gcc-mirror/gcc/releases/gcc-13.2.0/"}
PROGRESS = re.compile(r"\[\s*[0-9]+ of [0-9]+\] (Compiling|Linking) .*")


def elf_info(b: bytes) -> dict:
    """The machine, whether there is a program interpreter, and the number of
    DT_NEEDED entries of an ELF64 little-endian file."""
    if b[:4] != b"\x7fELF" or b[4] != 2 or b[5] != 1:
        raise ValueError("not an ELF64 little-endian file")
    machine = struct.unpack_from("<H", b, 18)[0]
    phoff, = struct.unpack_from("<Q", b, 32)
    phentsize, phnum = struct.unpack_from("<HH", b, 54)
    interp, needed = False, 0
    for i in range(phnum):
        p_type, _, p_offset, _, _, p_filesz = struct.unpack_from("<IIQQQQ", b, phoff + i * phentsize)
        if p_type == 3:
            interp = True
        elif p_type == 2:
            for k in range(0, p_filesz - 15, 16):
                tag, = struct.unpack_from("<q", b, p_offset + k)
                if tag == 0:
                    break
                needed += tag == 1
    return {"machine": machine, "interp": interp, "needed": needed}


def static(path) -> list:
    try:
        info = elf_info(Path(path).read_bytes())
    except (OSError, ValueError, struct.error) as e:
        return [f"{path}: {e}"]
    out = []
    if info["machine"] != 0x3E:
        out.append(f"{path}: machine {hex(info['machine'])}, not x86-64")
    if info["interp"] or info["needed"]:
        out.append(f"{path}: dynamic: program interpreter {info['interp']}, {info['needed']} DT_NEEDED")
    return out


def marks(path, which, name) -> list:
    try:
        b = Path(path).read_bytes()
    except OSError as e:
        return [f"{path}: {e}"]
    return [f"{path}: holds the {name} mark {m.decode()!r} {b.count(m)} time(s)" for m in which if m in b]


def normalise(entry):
    """(normalised name, path) of a line of the trace; None for a progress line
    of GHC; ValueError for a line that is neither."""
    e = entry.strip()
    if PROGRESS.fullmatch(e):
        return None
    m = re.fullmatch(r"\((.+?\.a)\)\S+", e) or re.fullmatch(r"(.+?\.a)\(\S+\)", e) or re.fullmatch(r"(\S+\.(?:a|o))", e)
    if not m:
        raise ValueError(f"not a path of the trace: {e!r}")
    path = posixpath.normpath(m.group(1))
    base = path.rsplit("/", 1)[-1]
    return ("ghc_N.o" if re.fullmatch(r"ghc_[0-9]+\.o", base) else base), path


def link_map(path) -> list:
    try:
        lines = Path(path).read_text(encoding="utf-8", errors="replace").splitlines()
    except OSError as e:
        return [f"{path}: {e}"]
    out, linked = [], {}
    for x in lines:
        if not x.strip():
            continue
        try:
            r = normalise(x)
        except ValueError as e:
            out.append(str(e))
            continue
        if r:
            linked.setdefault(r[0], set()).add(r[1])
    if set(linked) != set(EXPECTED):
        out.append(f"linked but not expected: {sorted(set(linked) - set(EXPECTED))}; "
                   f"expected but not linked: {sorted(set(EXPECTED) - set(linked))}")
    for base, paths in sorted(linked.items()):
        comp = EXPECTED.get(base)
        folder = FOLDERS.get(comp)
        if folder and not all((posixpath.dirname(p) + "/" == folder) if comp == MUSL else p.startswith(folder)
                              for p in paths):
            out.append(f"{base} not in {folder}: {sorted(paths)}")
    if not out:
        print(f"the link map has the {len(EXPECTED)} expected names, each in the folder of its component")
    return out


def owners(owners_file, apk_file) -> list:
    out, own, apk = [], {}, {}
    for x in Path(owners_file).read_text(encoding="utf-8").splitlines():
        if x.strip():
            p, pkg = x.split()
            print(f"OWNER {p} {pkg}")
            own[p.rsplit("/", 1)[-1]] = pkg
    for x in Path(apk_file).read_text(encoding="utf-8").splitlines():
        if x.strip():
            print(f"APK {x.strip()}")
            m = re.fullmatch(r"(\S+?)-([0-9]\S*)", x.strip())
            if m:
                apk[m.group(1)] = x.strip()
    for base, pkg in OWNED.items():
        if not re.fullmatch(re.escape(pkg) + r"-[0-9]\S*", own.get(base, "")):
            out.append(f"{base} is owned by {own.get(base)!r}, not by {pkg}")
    if sorted(apk) != sorted(PACKAGES):
        out.append(f"the versions are of {sorted(apk)}, not of {sorted(PACKAGES)}")
    return out


def fetch(url, tries=5) -> bytes:
    for k in range(tries):
        try:
            with urllib.request.urlopen(url, timeout=120) as r:
                return r.read()
        except (OSError, http.client.HTTPException) as e:
            print(f"{url}: {e!r}; try {k + 1} of {tries}", file=sys.stderr)
            time.sleep(10 * (k + 1))
    raise OSError(f"{url}: not downloaded")


def licences(sources_file, outdir) -> list:
    src = json.loads(Path(sources_file).read_text(encoding="utf-8"))
    outdir = Path(outdir)
    out = []

    def keep(f, origin, text, want):
        got = hashlib.sha256(text).hexdigest()
        if got != want:
            out.append(f"{f} ({origin}): sha256 {got}, not {want}")
            return
        (outdir / f).parent.mkdir(parents=True, exist_ok=True)
        (outdir / f).write_bytes(text)
        print(f"LICENSE_SHA256 {f} {got}")

    by_top = {}
    for f, t in src["texts"].items():
        by_top.setdefault(t["member"].split("/", 1)[0], {})[t["member"]] = (f, t["sha256"])
    for url, digest in src["sources"].items():
        name = url.rsplit("/", 1)[-1]
        top = re.sub(r"\.tar\.(gz|xz)$", "", name).replace("-src", "")
        wanted = dict(by_top.get(top, {}))
        if not wanted:
            out.append(f"{url}: no text of SOURCES is taken from it")
        try:
            data = fetch(url)
        except OSError as e:
            if top not in AT_TAG:
                out.append(str(e))
                continue
            print(f"{e}; its licence texts are taken from {AT_TAG[top]}", file=sys.stderr)
            for member, (f, want) in wanted.items():
                at = AT_TAG[top] + member.split("/", 1)[1]
                try:
                    keep(f, at, fetch(at), want)
                except OSError as other:
                    out.append(f"{e}; {other}")
                    break
            continue
        have = hashlib.sha256(data).hexdigest()
        if have != digest:
            out.append(f"{url}: sha256 {have}, not {digest}")
            continue
        mode = "r|xz" if name.endswith(".xz") else "r|gz"
        with tarfile.open(fileobj=io.BytesIO(data), mode=mode) as tar:
            for m in tar:
                if m.name in wanted and m.isfile():
                    f, want = wanted.pop(m.name)
                    keep(f, m.name, tar.extractfile(m).read(), want)
                if not wanted:
                    break
        for member, (f, _) in wanted.items():
            out.append(f"{url}: no member {member} for {f}")
    return out


def main(argv) -> int:
    cmds = {"static": (1, lambda a: static(a[0])),
            "no-gmp": (1, lambda a: marks(a[0], GMP_MARKS, "GMP")),
            "no-glibc": (1, lambda a: marks(a[0], GLIBC_MARKS, "glibc")),
            "link-map": (1, lambda a: link_map(a[0])),
            "owners": (2, lambda a: owners(a[0], a[1])),
            "licences": (2, lambda a: licences(a[0], a[1]))}
    if not argv or argv[0] not in cmds or len(argv) != cmds[argv[0]][0] + 1:
        print(__doc__, file=sys.stderr)
        return 2
    problems = cmds[argv[0]][1](argv[1:])
    for p in problems:
        print(f"check_evaluator.py {argv[0]}: {p}", file=sys.stderr)
    if not problems:
        print(f"check_evaluator.py {argv[0]}: ok")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
