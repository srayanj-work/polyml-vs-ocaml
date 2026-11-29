#!/usr/bin/env python3
"""Check that each sml/*.sml file and its ocaml/*.ml mirror define the same
top-level values, functions, types and exceptions, in the same order.

The two implementations are meant to be line-by-line translations; this
catches drift (a helper added or reordered on one side only).
"""

import re
import sys

PAIRS = [
    ("sml/strtab.sml", "ocaml/strtab.ml"),
    ("sml/kernel.sml", "ocaml/kernel.ml"),
    ("sml/pft.sml", "ocaml/pft.ml"),
    ("sml/main.sml", "ocaml/main.ml"),
]

SML_DEF = re.compile(r"^(?:fun|val|and|datatype|type|exception)\s+([A-Za-z_][A-Za-z0-9_']*)")
ML_DEF = re.compile(r"^(?:let(?:\s+rec)?|and|type|exception)\s+([A-Za-z_][A-Za-z0-9_']*)")

def names(path, pat):
    out = []
    for line in open(path):
        m = pat.match(line)
        if m:
            out.append(m.group(1))
    return out


def main():
    bad = 0
    for sml, ml in PAIRS:
        a, b = names(sml, SML_DEF), names(ml, ML_DEF)
        if a != b:
            bad += 1
            print("MISMATCH %s vs %s" % (sml, ml))
            for i in range(max(len(a), len(b))):
                x = a[i] if i < len(a) else "-"
                y = b[i] if i < len(b) else "-"
                mark = "  " if x == y else "!!"
                print("  %s %-28s %s" % (mark, x, y))
        else:
            print("ok   %s <-> %s (%d definitions)" % (sml, ml, len(a)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
