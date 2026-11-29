#!/usr/bin/env bash
# Benchmark the two replayers on the same trace files.
#
#   scripts/bench.sh LABEL BUILD_DIR FILE.pft ...
#
# 1. Checks both produce identical stdout (theorem digest) -- a speed number
#    for a kernel that computed something different is meaningless.
# 2. Measures peak RSS and in-process replay CPU time.
# 3. Times end-to-end wall clock with hyperfine (if installed).
# Results go to BUILD_DIR/results/LABEL.{md,json}.
set -euo pipefail
label=$1
b=$2
shift 2
runs=${BENCH_RUNS:-5}
out=$b/results
mkdir -p "$out"
poly=$b/replay-poly
ocaml=$b/replay-ocaml

ra=0; rc=0
a=$("$poly" "$@" 2>/dev/null) || ra=$?
c=$("$ocaml" "$@" 2>/dev/null) || rc=$?
if [ "$ra" != 0 ] || [ "$rc" != 0 ] || [ "$a" != "$c" ]; then
  {
    echo "## $label: FAILED (no timings)"
    echo
    echo "Poly/ML (exit $ra):"; echo '```'; echo "$a"; echo '```'
    echo "OCaml (exit $rc):"; echo '```'; echo "$c"; echo '```'
  } > "$out/$label.md"
  cat "$out/$label.md" >&2
  exit 1
fi
echo "$a" | sed 's/^/  /'

measure() {  # impl args -> "wall_seconds cpu_seconds max_rss_kb"
  local tmp; tmp=$(mktemp)
  /usr/bin/time -f "%e %M" -o "$tmp.time" "$1" "${@:2}" >/dev/null 2>"$tmp"
  read -r wall rss < <(tail -1 "$tmp.time")
  echo "$wall $(awk '/replay_cpu_seconds/ {print $2}' "$tmp") $rss"
  rm -f "$tmp" "$tmp.time"
}

min() { awk -v a="$1" -v b="$2" 'BEGIN { print (b == "" || a < b) ? a : b }'; }

{
  echo "## $label"
  echo
  echo '```'
  echo "$a"
  echo '```'
  echo
  echo "Best of $runs runs. CPU includes all threads (Poly/ML's GC is parallel)."
  echo
  echo "| impl | wall s | replay CPU s | peak RSS MB |"
  echo "|---|---|---|---|"
  for impl in poly ocaml; do
    bin=$b/replay-$impl
    bw=""; bc=""; rss=0
    for _ in $(seq "$runs"); do
      read -r w cpu r < <(measure "$bin" "$@")
      bw=$(min "$w" "$bw"); bc=$(min "$cpu" "$bc")
      [ "$r" -gt "$rss" ] && rss=$r
    done
    echo "| $impl | $bw | $bc | $((rss / 1024)) |"
  done
  echo
} > "$out/$label.md"

if command -v hyperfine >/dev/null; then
  # -N runs without a shell and splits on spaces: paths must not contain any.
  args=" $*"
  hyperfine --warmup 1 --runs "$runs" -N \
    --export-json "$out/$label.json" --export-markdown "$out/$label.hyperfine.md" \
    -n "Poly/ML" "$poly$args" -n "OCaml" "$ocaml$args" >&2
  { echo "Wall clock (hyperfine):"; echo; cat "$out/$label.hyperfine.md"; echo; } \
    >> "$out/$label.md"
fi
cat "$out/$label.md"
