#!/bin/sh
# Builds the evaluator as one static binary in the pinned Alpine Linux image,
# with the GHC 9.6.7 bindist whose bignum backend is native (no GMP), against
# musl (no glibc). Run by the step "Build the evaluator in Alpine" of
# .github/workflows/release.yml, from the root of the clone mounted at /w:
#
#   docker run --rm -v "$PWD:/w" -e GHC_LINK_FLAGS "$ALPINE_IMAGE" sh /w/packaging/build_in_alpine.sh
#
# Reads alpine-in/pins (GHC_BINDIST=NAME and GHC_BINDIST_SHA256=HEX, written by
# the step "Download the GHC bindist" from the pins of release.yml) and the
# bindist alpine-in/NAME. Writes evaluator/triel-eval and, in alpine-out/:
#   bindist.txt   "SHA256 NAME" of the bindist it installed (equal to the pin);
#   trace.txt     standard output and standard error of ghc, with the link
#                 trace of -optl-Wl,--trace;
#   owners.txt    "PATH PACKAGE-VERSION" of each file of OWNED (apk info --who-owns);
#   apk.txt       the versions of musl-dev, gcc and binutils (apk info -v);
#   rts-info.txt  triel-eval +RTS --info;
#   pins          a copy of alpine-in/pins.
# It prints none of the lines that the steps of the host print from these
# files (BINDIST_SHA256, LINKED, OWNER, APK, LICENSE_SHA256, EVALUATOR_SHA256,
# the GHC version): packaging/README.md.
set -eu

cd /w
in=/w/alpine-in
out=/w/alpine-out
rm -rf "$out"
mkdir -p "$out"

# The owner of the clone gets the files back, so that the steps of the host
# can read and write them.
owner=$(stat -c %u:%g /w)
give_back() {
  chown -R "$owner" "$out" 2>/dev/null || true
  [ ! -e evaluator/build ] || chown -R "$owner" evaluator/build
  [ ! -e evaluator/triel-eval ] || chown "$owner" evaluator/triel-eval
}
trap give_back EXIT

bindist=$(sed -n 's/^GHC_BINDIST=//p' "$in/pins")
pin=$(sed -n 's/^GHC_BINDIST_SHA256=//p' "$in/pins")
cp "$in/pins" "$out/pins"
case "$bindist" in
  ""|*/*) echo "build_in_alpine.sh: no bindist named in alpine-in/pins"; exit 1 ;;
esac

echo "build_in_alpine.sh: the Alpine packages"
apk add --no-cache bash curl xz tar gcc g++ musl-dev make perl ncurses-dev ncurses-static \
    libffi-dev file binutils git python3 > "$out/apk-add.log" 2>&1 || { tail -n 30 "$out/apk-add.log"; exit 1; }

echo "build_in_alpine.sh: the bindist $bindist, checked against its pin"
have=$(sha256sum "$in/$bindist" | cut -d' ' -f1)
if [ "$have" != "$pin" ]; then
  echo "build_in_alpine.sh: the bindist has the sha256 $have, not the pin $pin"
  exit 1
fi
echo "$have $bindist" > "$out/bindist.txt"
rm -rf /tmp/ghc-bindist
mkdir -p /tmp/ghc-bindist
tar -xJf "$in/$bindist" -C /tmp/ghc-bindist
(cd /tmp/ghc-bindist/ghc-9.6.7-x86_64-unknown-linux && ./configure --prefix=/opt/ghc && make install) \
    > "$out/ghc-install.log" 2>&1 || { tail -n 30 "$out/ghc-install.log"; exit 1; }
export PATH=/opt/ghc/bin:$PATH
ghc --version

echo "build_in_alpine.sh: the evaluator, with the link flags $GHC_LINK_FLAGS"
# GHC_LINK_FLAGS is split into words on purpose.
# shellcheck disable=SC2086
if ! ghc -O1 $GHC_LINK_FLAGS -optl-Wl,--trace -ievaluator/generated -outputdir evaluator/build \
    -o evaluator/triel-eval evaluator/Main.hs > "$out/trace.txt" 2>&1; then
  echo "build_in_alpine.sh: ghc failed; its output is in the trace (the step Link map prints it)"
  exit 1
fi

echo "build_in_alpine.sh: the owners of the files of OWNED and the versions of the packages"
: > "$out/owners.txt"
for f in libc.a libssp_nonshared.a libgcc.a libgcc_eh.a crtbeginT.o; do
  p=$(grep -E "(^|/)$f\$" "$out/trace.txt" | head -n 1)
  if [ -z "$p" ]; then
    # not linked (a dynamic link, say): the step of the owners fails on it
    echo "not-linked/$f none" >> "$out/owners.txt"
    continue
  fi
  p=$(realpath "$p")
  pkg=$(apk info --who-owns "$p" | sed -n 's/.* is owned by //p')
  echo "$p ${pkg:-none}" >> "$out/owners.txt"
done
apk info -v | grep -E '^(musl-dev|gcc|binutils)-[0-9]' > "$out/apk.txt"

evaluator/triel-eval +RTS --info > "$out/rts-info.txt"
echo "build_in_alpine.sh: done"
