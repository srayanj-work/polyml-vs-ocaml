#!/usr/bin/env bash
# Build HOL4's own PFT replayer (src/postkernel/prooftrace/PFTReplay, on the
# standard kernel std-thm.ML) as a standalone Poly/ML executable.  No HOL4
# source is modified: a copy of vendor/HOL is built with the stock
# (non-tracing) kernel, up to the prooftrace directory, and our driver
# hol4/poly/main.sml is linked against it by HOL4's own Holmake.
#
#   scripts/build-hol4-replay.sh BUILD_DIR      -> BUILD_DIR/replay-hol4-poly
#
# Uses whatever `poly` is on PATH (the benchmark Poly/ML).
set -euo pipefail
b=$(mkdir -p "$1" && CDPATH= cd -- "$1" && pwd)
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
hol=$b/hol-std

if [ ! -f "$hol/.built" ]; then
  rm -rf "$hol"
  mkdir -p "$hol"
  git -C "$root/vendor/HOL" archive HEAD | tar -x -C "$hol"
  (cd "$hol" && poly < tools/smart-configure.sml > configure.log 2>&1)
  # The kernel sequence, cut after the prooftrace directory: that is all
  # PFTReplay needs (it is what HOL4's own MLton pft-replay.mlb compiles).
  sed '/^src\/postkernel\/prooftrace$/q' "$hol/tools/sequences/kernel" \
    > "$hol/replay-seq"
  (cd "$hol" && bin/build --stdknl --seq=replay-seq --no-helpdocs \
     --no-mdbook -j"$(nproc)" > build.log 2>&1) || {
    # bin/build's final help/stamp steps may need more of HOL than we built;
    # what matters is that the prooftrace directory finished.
    [ -f "$hol/src/postkernel/prooftrace/.hol/objs/PFTReplay.uo" ] || {
      tail -40 "$hol/build.log" >&2; exit 1; }
  }
  touch "$hol/.built"
fi

drv=$hol/pft-bench-driver
rm -rf "$drv"
mkdir -p "$drv"
cp "$root/hol4/poly/main.sml" "$drv/replayMain.sml"
cp "$root/hol4/poly/build.sml" "$drv/build.sml"
(cd "$drv" && "$hol/bin/hol" run --poly build.sml > export.log 2>&1) || {
  tail -40 "$drv/export.log" >&2; exit 1; }
(cd "$drv" && polyc -o "$b/replay-hol4-poly" replay-hol4-poly.o)
echo "built $b/replay-hol4-poly"
