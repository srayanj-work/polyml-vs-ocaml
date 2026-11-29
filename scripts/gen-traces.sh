#!/usr/bin/env bash
# Build HOL4 (vendor/HOL, pinned) with the tracing kernel and convert theory
# proof dumps into portable PFT files for the two replayers.
#
#   scripts/gen-traces.sh TRACING_POLY_PREFIX OUTDIR [THEORY ...]
#
# Writes OUTDIR/<thy>.pft for each theory and OUTDIR/order (replay order).
# The HOL build happens in a copy (OUTDIR/../hol-trknl) so the submodule
# stays clean.  Default theories: the core chain up to numeral, which needs
# no COMPUTE (unsupported by the small kernels; see README).  Theories they
# LOAD from are added automatically, and OUTDIR/order is dependency-sorted.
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

# Emit the requested theories, then every theory they LOAD from (HOL4
# theories use theorems from non-parent theories, e.g. relation needs the
# metis/meson context theories), until the set is closed.
trace_of() {
  find "$hol/src" -path "*/.hol/objs/${1}Theory.tr.gz" -print -quit
}
declare -A seen=()
edges=$(mktemp)
trap 'rm -f "$edges"' EXIT
queue=("${theories[@]}")
while [ "${#queue[@]}" -gt 0 ]; do
  thy=${queue[0]}
  queue=("${queue[@]:1}")
  [ -n "${seen[$thy]:-}" ] && continue
  seen[$thy]=1
  tr=$(trace_of "$thy")
  if [ -z "$tr" ]; then
    echo "no trace for theory $thy" >&2
    exit 1
  fi
  "$hol/src/postkernel/prooftrace/pft.sh" emit --ruleset hol4 \
    --trace "$tr" --output "$out/$thy.pft"
  echo "emitted $thy.pft ($(stat -c %s "$out/$thy.pft") bytes)"
  echo "$thy $thy" >> "$edges"
  for dep in $(python3 "$root/scripts/pft-deps.py" "$out/$thy.pft"); do
    # The scan can over-report; only names HOL4 built a theory for count.
    [ -n "$(trace_of "$dep")" ] || continue
    echo "$dep $thy" >> "$edges"
    queue+=("$dep")
  done
done
tsort "$edges" | sed 's/$/.pft/' > "$out/order"
echo "replay order: $(tr '\n' ' ' < "$out/order")"
