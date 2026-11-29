#!/usr/bin/env bash
# Correctness checks: both replayers must agree exactly, accept valid traces
# and reject unsound ones.   scripts/test.sh BUILD_DIR
set -euo pipefail
b=${1:-_build}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
poly=$b/replay-poly
ocaml=$b/replay-ocaml
fails=0

# run IMPL FILE... -> prints stdout, returns exit code (stderr dropped)
run() { "$@" 2>/dev/null; }

check_same() {
  local name=$1; shift
  local a b ra rb
  a=$(run "$poly" "$@") && ra=0 || ra=$?
  b=$(run "$ocaml" "$@") && rb=0 || rb=$?
  if [ "$a" != "$b" ] || [ "$ra" != "$rb" ]; then
    echo "FAIL $name: outputs differ"
    diff <(echo "$a"; echo "rc=$ra") <(echo "$b"; echo "rc=$rb") || true
    fails=$((fails + 1))
    return 1
  fi
  REPLY_OUT=$a
  REPLY_RC=$ra
}

python3 "$here/pftgen.py" basic "$b/basic.pft"
if check_same basic "$b/basic.pft"; then
  if [ "$REPLY_RC" = 0 ] && grep -qx "saved 48" <<<"$REPLY_OUT"; then
    echo "ok   basic ($(grep digest <<<"$REPLY_OUT"))"
  else
    echo "FAIL basic: unexpected result"; echo "$REPLY_OUT"; fails=$((fails + 1))
  fi
fi

rm -rf "$b/bad"
python3 "$here/pftgen.py" bad "$b/bad"
for f in "$b"/bad/*.pft; do
  n=$(basename "$f" .pft)
  if check_same "bad/$n" "$f"; then
    if [ "$REPLY_RC" != 0 ] && grep -q "^error " <<<"$REPLY_OUT"; then
      echo "ok   bad/$n rejected: ${REPLY_OUT#error }"
    else
      echo "FAIL bad/$n: unsound trace accepted"; fails=$((fails + 1))
    fi
  fi
done

python3 "$here/pftgen.py" synth "$b/synth-small.pft" 200 5
if check_same synth-small "$b/synth-small.pft"; then
  if [ "$REPLY_RC" = 0 ]; then echo "ok   synth-small"; else
    echo "FAIL synth-small: $REPLY_OUT"; fails=$((fails + 1)); fi
fi

if [ "$fails" -ne 0 ]; then
  echo "$fails failure(s)"
  exit 1
fi
echo "all tests passed"
