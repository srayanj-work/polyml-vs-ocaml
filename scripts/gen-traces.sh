#!/usr/bin/env bash
# Build HOL4 (vendor/HOL, pinned) with the tracing kernel and convert theory
# proof dumps into portable PFT files for the two replayers.
#
#   scripts/gen-traces.sh TRACING_POLY_PREFIX OUTDIR [THEORY ...]
#
# Writes OUTDIR/<thy>.pft for each theory and OUTDIR/order (replay order).
# The HOL build happens in a copy (OUTDIR/../hol-trknl) so the submodule
# stays clean.  Default theories: the core chain up to numeral, which needs
# no COMPUTE (unsupported by the small kernels; see README).
set -euo pipefail

if [ "$#" -lt 2 ]; then
  echo "usage: $0 TRACING_POLY_PREFIX OUTDIR [THEORY ...]" >&2
  exit 2
fi
poly_prefix=$1
out=$2
shift 2
theories=("$@")
if [ "${#theories[@]}" -eq 0 ]; then
  theories=(bool marker num sat combin relation prim_rec pair arithmetic numeral)
fi

root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
mkdir -p "$out"
out=$(CDPATH= cd -- "$out" && pwd)
hol="$out/../hol-trknl"
seq=${HOL_SEQ:-tools/sequences/upto-parallel}

export PATH="$poly_prefix/bin:$PATH"

if [ ! -x "$hol/bin/hol" ]; then
  rm -rf "$hol"
  mkdir -p "$hol"
  git -C "$root/vendor/HOL" archive HEAD | tar -x -C "$hol"
  (cd "$hol" && poly < tools/smart-configure.sml > configure.log 2>&1)
  (cd "$hol" && bin/build --trknl --seq="$seq" -j"$(nproc)" > build.log 2>&1) || {
    tail -50 "$hol/build.log" >&2
    exit 1
  }
fi
(cd "$hol" && bin/Holmake --poly_not_hol -C src/postkernel/prooftrace PFTCLI.uo \
   > pftcli.log 2>&1) || { tail -30 "$hol/pftcli.log" >&2; exit 1; }

: > "$out/order"
for thy in "${theories[@]}"; do
  tr=$(find "$hol/src" -path "*/.hol/objs/${thy}Theory.tr.gz" -print -quit)
  if [ -z "$tr" ]; then
    echo "no trace for theory $thy" >&2
    exit 1
  fi
  "$hol/src/postkernel/prooftrace/pft.sh" emit --ruleset hol4 \
    --trace "$tr" --output "$out/$thy.pft"
  echo "$thy.pft" >> "$out/order"
  echo "emitted $thy.pft ($(stat -c %s "$out/$thy.pft") bytes)"
done
