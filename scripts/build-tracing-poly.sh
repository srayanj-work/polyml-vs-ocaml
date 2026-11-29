#!/usr/bin/env bash
# Build the Poly/ML fork whose PolyML.exportSmallToFD HOL4's tracing kernel
# (--trknl) needs, into PREFIX.  Only trace *generation* uses this Poly/ML;
# the benchmark itself runs on stock Poly/ML (see scripts/build-poly.sh).
# Adapted from dnezam/candle-self-verification's build-poly.sh.
set -euo pipefail

if [ "$#" -ne 1 ]; then
  echo "usage: $0 /absolute/install/prefix" >&2
  exit 2
fi
prefix=$1
case "$prefix" in /*) ;; *) echo "prefix must be absolute" >&2; exit 2 ;; esac
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
rev=$("$here/pin.sh" polyml_tracing)
sha=$("$here/pin.sh" polyml_tracing_sha256)

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cd "$work"
curl -fsSL -o polyml.tar.gz "https://codeload.github.com/digama0/polyml/tar.gz/$rev"
echo "$sha  polyml.tar.gz" | sha256sum -c -
tar xzf polyml.tar.gz
(cd "polyml-$rev" && ./configure --prefix="$prefix" >/dev/null &&
   make -j"$(nproc)" >/dev/null && make install >/dev/null)

cat > probe.sml <<'EOF'
val fd = Posix.FileSys.creat ("probe.tr",
  Posix.FileSys.S.flags [Posix.FileSys.S.irusr, Posix.FileSys.S.iwusr]);
val () = PolyML.exportSmallToFD (fd, 17);
val () = Posix.IO.close fd;
EOF
"$prefix/bin/poly" --script probe.sml
actual=$(od -An -tx1 probe.tr | tr -d ' \n')
if [ "$actual" != 2300000000000000 ]; then
  echo "exportSmallToFD probe wrote $actual; expected 2300000000000000" >&2
  exit 1
fi
echo "tracing Poly/ML $rev installed in $prefix"
