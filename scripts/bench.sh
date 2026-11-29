#!/usr/bin/env bash
# Benchmark replayers on the same trace files.
#
#   [IMPLS="poly ocaml ..."] scripts/bench.sh LABEL BUILD_DIR FILE.pft ...
#
# IMPLS names BUILD_DIR/replay-IMPL binaries (default: poly ocaml).
# 1. Checks they all produce the same summary (theorem digest; the small
#    kernels' extra command count is ignored) -- a speed number for a kernel
#    that computed something different is meaningless.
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
read -r -a impls <<< "${IMPLS:-poly ocaml}"

summary() { grep -v '^commands ' <<<"$1" || true; }

name_of() {
  case $1 in
    poly) echo "Poly/ML" ;;
    ocaml) echo "OCaml" ;;
    hol4-poly) echo "HOL4 PFTReplay (Poly/ML)" ;;
    hol4-ocaml) echo "HOL4 PFTReplay port (OCaml)" ;;
    *) echo "$1" ;;
  esac
}

declare -A res=() rcs=()
ok=1
for i in "${impls[@]}"; do
  r=0
  res[$i]=$("$b/replay-$i" "$@" 2>/dev/null) || r=$?
  rcs[$i]=$r
  if [ "$r" != 0 ] ||
     [ "$(summary "${res[$i]}")" != "$(summary "${res[${impls[0]}]}")" ]; then
    ok=0
  fi
done
if [ "$ok" != 1 ]; then
  {
    echo "## $label: FAILED (no timings)"
    echo
    for i in "${impls[@]}"; do
      echo "$i (exit ${rcs[$i]}):"; echo '```'; echo "${res[$i]}"; echo '```'
    done
  } > "$out/$label.md"
  cat "$out/$label.md" >&2
  exit 1
fi
a=$(summary "${res[${impls[0]}]}")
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
  for impl in "${impls[@]}"; do
    bin=$b/replay-$impl
    bw=""; bc=""; rss=0
    for _ in $(seq "$runs"); do
      read -r w cpu r < <(measure "$bin" "$@")
      bw=$(min "$w" "$bw"); bc=$(min "$cpu" "$bc")
      [ "$r" -gt "$rss" ] && rss=$r
    done
    echo "| $(name_of "$impl") | $bw | $bc | $((rss / 1024)) |"
  done
  echo
} > "$out/$label.md"

if command -v hyperfine >/dev/null; then
  # -N runs without a shell and splits on spaces: paths must not contain any.
  args=" $*"
  hf=()
  for impl in "${impls[@]}"; do hf+=(-n "$(name_of "$impl")" "$b/replay-$impl$args"); done
  hyperfine --warmup 1 --runs "$runs" -N \
    --export-json "$out/$label.json" --export-markdown "$out/$label.hyperfine.md" \
    "${hf[@]}" >&2
  { echo "Wall clock (hyperfine):"; echo; cat "$out/$label.hyperfine.md"; echo; } \
    >> "$out/$label.md"
fi
cat "$out/$label.md"
