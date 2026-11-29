#!/usr/bin/env bash
# Correctness checks: the replayers must agree exactly, accept valid traces
# and reject unsound ones.   [IMPLS="poly ocaml ..."] scripts/test.sh BUILD_DIR
#
# IMPLS names BUILD_DIR/replay-IMPL binaries (default: poly ocaml).  Replayers
# of one family (the small kernels poly/ocaml, or HOL4's replayer hol4-poly
# and its port hol4-ocaml) must print identical stdout and exit codes.
# Across families, valid traces must give the same summary (the small
# kernels also print a command count, which is ignored), and unsound traces
# must be rejected by every replayer, each family in its own words.
set -euo pipefail
b=${1:-_build}
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
read -r -a impls <<< "${IMPLS:-poly ocaml}"
fails=0
cross=1   # compare across families (cleared for the fixtures below)

# Fixtures the small kernels reject but HOL4's kernel accepts: redefining a
# constant retires the old one in HOL4 (KernelSig.insert), while the small
# kernels make it an error (README, "The kernel").  HOL4's replayer and its
# port must still agree with each other on these.
HOL4_ACCEPTS=" redefine_const "

family() { case $1 in hol4-*) echo hol4 ;; *) echo small ;; esac; }

# run IMPL FILE... -> prints stdout, returns exit code (stderr dropped)
run() { "$b/replay-$1" "${@:2}" 2>/dev/null; }

summary() { grep -v '^commands ' <<<"$1" || true; }

# Runs every implementation; sets REPLY_OUT/REPLY_RC from the first one.
# Fails if two implementations disagree (see the header comment).
check_same() {
  local name=$1; shift
  local -A out=() rc=() first=()
  local i o r f
  for i in "${impls[@]}"; do
    o=$(run "$i" "$@") && r=0 || r=$?
    out[$i]=$o; rc[$i]=$r
  done
  local ref=${impls[0]} bad=0
  for i in "${impls[@]}"; do
    f=$(family "$i")
    if [ -z "${first[$f]:-}" ]; then first[$f]=$i; fi
    local j=${first[$f]}
    # same family: byte-identical stdout and exit code
    if [ "${out[$i]}" != "${out[$j]}" ] || [ "${rc[$i]}" != "${rc[$j]}" ]; then
      echo "FAIL $name: $j and $i differ"
      diff <(echo "${out[$j]}"; echo "rc=${rc[$j]}") \
           <(echo "${out[$i]}"; echo "rc=${rc[$i]}") || true
      bad=1
    fi
    # across families: same verdict, and the same summary on success
    if [ "$cross" = 1 ] && [ "$(family "$ref")" != "$f" ]; then
      if [ "${rc[$ref]}" = 0 ] || [ "${rc[$i]}" = 0 ]; then
        if [ "$(summary "${out[$ref]}")" != "$(summary "${out[$i]}")" ] ||
           [ "${rc[$ref]}" != "${rc[$i]}" ]; then
          echo "FAIL $name: $ref and $i differ"
          diff <(summary "${out[$ref]}"; echo "rc=${rc[$ref]}") \
               <(summary "${out[$i]}"; echo "rc=${rc[$i]}") || true
          bad=1
        fi
      fi
    fi
  done
  if [ "$bad" != 0 ]; then
    fails=$((fails + 1))
    return 1
  fi
  REPLY_OUT=${out[$ref]}
  REPLY_RC=${rc[$ref]}
  REPLY_ALL=""
  for i in "${impls[@]}"; do REPLY_ALL+="${out[$i]}"$'\n'; done
  REPLY_LAST_RC=${rc[${impls[-1]}]}
  REPLY_LAST=${out[${impls[-1]}]}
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
  if [[ "$HOL4_ACCEPTS" == *" $n "* ]] &&
     [ "$(family "${impls[0]}")" != "$(family "${impls[-1]}")" ]; then
    cross=0
    if check_same "bad/$n" "$f"; then
      if [ "$REPLY_RC" != 0 ] && [ "$REPLY_LAST_RC" = 0 ]; then
        echo "ok   bad/$n rejected by the small kernels, accepted by HOL4" \
             "($(grep digest <<<"$REPLY_LAST"))"
      else
        echo "FAIL bad/$n: expected small kernels to reject and HOL4 to accept"
        fails=$((fails + 1))
      fi
    fi
    cross=1
    continue
  fi
  if check_same "bad/$n" "$f"; then
    if [ "$REPLY_RC" != 0 ] && grep -q "^error " <<<"$REPLY_OUT"; then
      echo "ok   bad/$n rejected: ${REPLY_OUT#error }"
      if [ "${#impls[@]}" -gt 2 ]; then
        grep "^error HOL_ERR\|^error Fail" <<<"$REPLY_ALL" | head -1 |
          sed 's/^error /       hol4: /' || true
      fi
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
