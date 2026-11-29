#!/usr/bin/env bash
# Correctness checks: the replayers must agree exactly, accept valid traces
# and reject unsound ones.   [IMPLS="poly ocaml"] scripts/test.sh BUILD_DIR
#
# IMPLS names BUILD_DIR/replay-IMPL binaries of one family: the small kernels
# (poly ocaml, the default) or HOL4's replayer and its OCaml port
# (hol4-poly hol4-ocaml).  They must print identical stdout and exit codes.
# Families are never compared with each other: they are different kernels.
set -euo pipefail
b=${1:-_build}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
read -r -a impls <<< "${IMPLS:-poly ocaml}"
fails=0

family() { case $1 in hol4-*) echo hol4 ;; *) echo small ;; esac; }
fam=$(family "${impls[0]}")
for i in "${impls[@]}"; do
  if [ "$(family "$i")" != "$fam" ]; then
    echo "IMPLS mixes replayer families (${impls[*]}); test one family at a time" >&2
    exit 2
  fi
done

# Fixtures HOL4's kernel accepts although the small kernels reject them:
# redefining a constant retires the old one in HOL4 (KernelSig.insert),
# while the small kernels make it an error (README, "The kernel").
HOL4_ACCEPTS=" redefine_const "

# run IMPL FILE... -> prints stdout, returns exit code (stderr dropped)
run() { "$b/replay-$1" "${@:2}" 2>/dev/null; }

# Runs every implementation; sets REPLY_OUT/REPLY_RC from the first one.
check_same() {
  local name=$1; shift
  local ref=${impls[0]} a ra o r i bad=0
  a=$(run "$ref" "$@") && ra=0 || ra=$?
  for i in "${impls[@]:1}"; do
    o=$(run "$i" "$@") && r=0 || r=$?
    if [ "$a" != "$o" ] || [ "$ra" != "$r" ]; then
      echo "FAIL $name: $ref and $i differ"
      diff <(echo "$a"; echo "rc=$ra") <(echo "$o"; echo "rc=$r") || true
      bad=1
    fi
  done
  if [ "$bad" != 0 ]; then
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
    if [ "$fam" = hol4 ] && [[ "$HOL4_ACCEPTS" == *" $n "* ]]; then
      if [ "$REPLY_RC" = 0 ]; then
        echo "ok   bad/$n accepted, as HOL4's kernel does ($(grep digest <<<"$REPLY_OUT"))"
      else
        echo "FAIL bad/$n: HOL4's kernel accepts this: $REPLY_OUT"; fails=$((fails + 1))
      fi
    elif [ "$REPLY_RC" != 0 ] && grep -q "^error " <<<"$REPLY_OUT"; then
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

# Real HOL4 traces, when present (make traces).
if [ -n "${TRACES:-}" ] && [ -f "$TRACES/order" ]; then
  mapfile -t tr < <(sed "s|^|$TRACES/|" "$TRACES/order")
  if check_same hol4-traces "${tr[@]}"; then
    if [ "$REPLY_RC" = 0 ]; then
      echo "ok   hol4-traces ($(grep saved <<<"$REPLY_OUT"), $(grep digest <<<"$REPLY_OUT"))"
    else
      echo "FAIL hol4-traces: $REPLY_OUT"; fails=$((fails + 1))
    fi
  fi
fi

if [ "$fails" -ne 0 ]; then
  echo "$fails failure(s)"
  exit 1
fi
echo "all tests passed (${impls[*]})"
