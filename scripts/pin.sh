#!/usr/bin/env bash
# Print one field of pins.json:  scripts/pin.sh hol
set -euo pipefail
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
python3 -c 'import json, sys; print(json.load(open(sys.argv[1]))[sys.argv[2]])' \
  "$root/pins.json" "$1"
