#!/usr/bin/env bash
# Build the pinned OCaml compiler with flambda into PREFIX (no opam needed).
set -euo pipefail
if [ "$#" -ne 1 ]; then echo "usage: $0 /absolute/prefix" >&2; exit 2; fi
prefix=$1
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
ver=$("$here/pin.sh" ocaml_bench)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
curl -fsSL "https://github.com/ocaml/ocaml/archive/refs/tags/$ver.tar.gz" |
  tar xz -C "$work"
cd "$work"/ocaml-*
./configure --prefix="$prefix" --enable-flambda >/dev/null
make -j"$(nproc)" >/dev/null
make install >/dev/null
"$prefix/bin/ocamlopt" -version
"$prefix/bin/ocamlopt" -config-var flambda
