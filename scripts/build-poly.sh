#!/usr/bin/env bash
# Build stock Poly/ML (the benchmark compiler) into PREFIX.
set -euo pipefail
if [ "$#" -ne 1 ]; then echo "usage: $0 /absolute/prefix" >&2; exit 2; fi
prefix=$1
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
tag=$("$here/pin.sh" polyml_bench)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL "https://github.com/polyml/polyml/archive/refs/tags/$tag.tar.gz" |
  tar xz -C "$work"
cd "$work"/polyml-*
./configure --prefix="$prefix" >/dev/null
make -j"$(nproc)" >/dev/null
make install >/dev/null
"$prefix/bin/poly" -v
