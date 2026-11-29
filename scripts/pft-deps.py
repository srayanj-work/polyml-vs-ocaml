#!/usr/bin/env python3
"""List the theories a PFT file LOADs theorems from.

    scripts/pft-deps.py FILE.pft

Prints one theory name per line (sorted, excluding the file's own theory,
taken from the filename).  Used by gen-traces.sh to close the requested
theory list under dependencies: HOL4 theories LOAD theorems from theories
that are not declared parents (e.g. relation uses metis/meson context
theories through their libraries).

This scans for the LOAD encoding (0x51, varint id, varint length, "thy$name")
instead of decoding every opcode, so it can report spurious matches inside
other operands. Callers drop names with no HOL4 trace, and replay itself
still fails loudly on a missing dependency.
"""

import os
import re
import sys

NAME = re.compile(rb"\A[A-Za-z_][A-Za-z0-9_']*\$")


def varint(buf, i):
    v = shift = 0
    while i < len(buf):
        b = buf[i]
        i += 1
        v |= (b & 0x7F) << shift
        shift += 7
        if not b & 0x80:
            return v, i
        if shift > 63:
            break
    return None, i


def deps(buf):
    out = set()
    i = buf.find(b"\x51")
    while i >= 0:
        _, j = varint(buf, i + 1)
        n, k = varint(buf, j)
        if n is not None and 0 < n < 4096 and k + n <= len(buf):
            m = NAME.match(buf[k:k + n])
            if m:
                out.add(m.group(0)[:-1].decode())
        i = buf.find(b"\x51", i + 1)
    return out


def main():
    path = sys.argv[1]
    own = os.path.basename(path).rsplit(".", 1)[0]
    with open(path, "rb") as f:
        found = deps(f.read())
    for thy in sorted(found - {own}):
        print(thy)


if __name__ == "__main__":
    main()
