#!/usr/bin/env python3
"""Check that the OCaml port in hol4/ocaml/ mirrors the HOL4 sources it
translates (vendor/HOL), definition by definition and in the same order.

For each pair, both files' top-level definitions are listed (fun/val/and/
datatype/type/exception for SML; let/and/type/exception for OCaml).  An SML
value name is compared after lower-casing its first letter, because OCaml
values cannot start with a capital (ASSUME -> aSSUME); exception names are
compared as they are.

  * Every definition the two files share must appear in the same order.
  * OCaml-only definitions must be listed in the pair's `extra` (the
    Poly/ML-faithful equality functions, SML basis types OCaml lacks, ...).
  * SML definitions the port leaves out (printing, theory files, concurrency,
    COMPUTE, ...) must match scripts/hol4-mirror-not-ported.txt exactly, so a
    newly dropped definition, or a HOL4 update, shows up as a failure.
    `--write-manifest` regenerates that file after a deliberate change.

Run from the repository root.
"""

import re
import sys

HOL = "vendor/HOL/"
ML = "hol4/ocaml/"

SML_DEF = re.compile(
    r"^( *)(?:local\s+)?(fun|val|and|datatype|type|exception)\s+"
    r"([A-Za-z_][A-Za-z0-9_']*)")
ML_DEF = re.compile(
    r"^( *)(let(?:\s+rec)?|and|type|exception)\s+([A-Za-z_][A-Za-z0-9_']*)")
MANIFEST = "scripts/hol4-mirror-not-ported.txt"
ML_MODULE = re.compile(r"^module\s+\w+.*=\s*struct\s*$")

# (sml file, ocaml file, max SML indent, max OCaml indent outside modules,
#  OCaml-only definitions, SML name -> OCaml name where it is not the
#  first-letter-lowered SML name)
PAIRS = [
    ("src/portableML/Portable.sml", "portable.ml", 0, 0,
     "order Fail Subscript Interrupt int_compare string_compare cross "
     "pointer_eq make_counter", {}),
    ("src/prekernel/Feedback.sml", "feedback.ml", 3, 0,
     "locn origin hol_error exn_message", {}),
    ("src/prekernel/Lib.sml", "lib.ml", 0, 0, "", {}),
    ("src/portableML/Redblackset.sml", "redblackset.ml", 6, 0, "", {}),
    ("src/portableML/HOLset.sml", "holset.ml", 2, 0, "", {}),
    ("src/portableML/Redblackmap.sml", "redblackmap.ml", 4, 0, "", {}),
    ("tools-poly/poly/Binarymap.sml", "binarymap.ml", 4, 0, "", {}),
    ("tools-poly/poly/Listsort.sml", "listsort.ml", 0, 0, "", {}),
    ("src/portableML/Table.sml", "table.ml", 2, 0, "", {}),
    ("src/prekernel/Lexis.sml", "lexis.ml", 0, 0, "", {}),
    ("src/prekernel/Nonce.sml", "nonce.ml", 2, 0, "", {}),
    ("src/prekernel/Dep.sml", "dep.ml", 0, 0, "", {}),
    ("src/prekernel/Tag.sml", "tag.ml", 0, 0, "is_print", {}),
    ("src/prekernel/Count.sml", "count.ml", 0, 0, "", {}),
    ("src/prekernel/KernelSig.sml", "kernelSig.ml", 2, 0, "eq_kernelid", {}),
    ("src/prekernel/Type_dtype.sml", "type_dtype.ml", 0, 0,
     "eq_hol_type eq_hol_types eq_tyconst eq_holty", {}),
    ("src/prekernel/Context.sml", "context.ml", 4, 0, "", {}),
    ("src/0/Subst.sml", "subst.ml", 0, 0, "", {}),
    ("src/0/KernelTypes.sml", "kernelTypes.ml", 0, 0, "eq_term eq_subs", {}),
    ("src/0/Type.sml", "type.ml", 2, 0,
     # SML binds it with a record pattern: val {get=getvc,...} = ...
     "getvc", {}),
    ("src/0/Term.sml", "term.ml", 6, 0, "", {}),
    ("src/thm/std-thm.ML", "thm.ml", 2, 0, "", {"Assert": "assert_"}),
    ("src/postkernel/prooftrace/PFTReader.sml", "pFTReader.ml", 0, 0,
     "hex", {}),
    ("src/postkernel/prooftrace/PFTReplay.sml", "pFTReplay.ml", 2, 2,
     # array writes, which SML does with Array.update inline
     "set clear",
     {"try": "try_"}),
]

def strip_sml_comments(text):
    out, depth, i, n = [], 0, 0, len(text)
    in_str = False
    while i < n:
        c = text[i]
        if depth == 0 and in_str:
            out.append(c)
            if c == "\\":
                out.append(text[i + 1:i + 2]); i += 2; continue
            if c == '"':
                in_str = False
            i += 1; continue
        if text.startswith("(*", i):
            depth += 1; i += 2; continue
        if depth > 0 and text.startswith("*)", i):
            depth -= 1; i += 2; continue
        if depth > 0:
            out.append("\n" if c == "\n" else " "); i += 1; continue
        if c == '"':
            in_str = True
        out.append(c); i += 1
    return "".join(out)

strip_ml_comments = strip_sml_comments   # same comment syntax

SML_SIG = re.compile(r"^signature\b")

def sml_names(path, max_indent):
    names, in_sig = [], False
    for line in strip_sml_comments(open(path).read()).splitlines():
        if SML_SIG.match(line):
            in_sig = True
        if in_sig:
            if line.rstrip() in ("end", "end;"):
                in_sig = False
            continue
        m = SML_DEF.match(line)
        if m and len(m.group(1)) <= max_indent:
            names.append((m.group(2), m.group(3)))
    return names

def ml_names(path, max_indent):
    names, in_module = [], False
    for line in strip_ml_comments(open(path).read()).splitlines():
        if ML_MODULE.match(line):
            in_module = True
            continue
        if in_module and line.rstrip() == "end":
            in_module = False
            continue
        m = ML_DEF.match(line)
        limit = max(max_indent, 2) if in_module else max_indent
        if m and len(m.group(1)) <= limit:
            names.append(m.group(3))
    return names

def lcs(a, b):
    """Index sets of a longest common subsequence of a and b."""
    n, m = len(a), len(b)
    t = [[0] * (m + 1) for _ in range(n + 1)]
    for i in range(n - 1, -1, -1):
        for j in range(m - 1, -1, -1):
            t[i][j] = (t[i + 1][j + 1] + 1 if a[i] == b[j]
                       else max(t[i + 1][j], t[i][j + 1]))
    i = j = 0
    ia, jb = set(), set()
    while i < n and j < m:
        if a[i] == b[j]:
            ia.add(i); jb.add(j); i += 1; j += 1
        elif t[i + 1][j] >= t[i][j + 1]:
            i += 1
        else:
            j += 1
    return ia, jb

def ml_spelling(kind, name, rename):
    if name in rename:
        return rename[name]
    if kind == "exception":
        return name
    return name[:1].lower() + name[1:]

def read_manifest():
    out = {}
    try:
        for line in open(MANIFEST):
            line = line.strip()
            if line and not line.startswith("#"):
                f, _, rest = line.partition(":")
                out[f.strip()] = rest.split()
    except FileNotFoundError:
        pass
    return out

def main():
    write = "--write-manifest" in sys.argv[1:]
    manifest = read_manifest()
    new_manifest = []
    bad = total = dropped_total = 0
    for (sml, ml, sml_ind, ml_ind, extra, rename) in PAIRS:
        a = [ml_spelling(k, n, rename) for (k, n) in sml_names(HOL + sml, sml_ind)]
        b = ml_names(ML + ml, ml_ind)
        extra_set = set(extra.split())
        bset, aset = set(b), set(a)
        problems = []
        for name in sorted(extra_set - bset):
            problems.append("extra list names %r, not defined in %s" % (name, ml))
        a = [n for n in a if n != "_"]
        b = [n for n in b if n != "_"]
        b_core = [n for n in b if n not in extra_set]
        matched_a, matched_b = lcs(a, b_core)
        for j, name in enumerate(b_core):
            if j not in matched_b:
                problems.append("%r in the port has no counterpart in this "
                                "position of %s" % (name, sml))
        dropped = [n for i, n in enumerate(a) if i not in matched_a]
        new_manifest.append("%s: %s" % (sml, " ".join(dropped)))
        if not write and manifest.get(sml, []) != dropped:
            was, now = set(manifest.get(sml, [])), set(dropped)
            problems.append("not-ported list changed: newly dropped %s, "
                            "newly ported %s (rerun with --write-manifest "
                            "if deliberate)" % (sorted(now - was) or "-",
                                                sorted(was - now) or "-"))
        shared_a = [a[i] for i in sorted(matched_a)]
        shared_b = [b_core[j] for j in sorted(matched_b)]
        if problems:
            bad += 1
            print("MISMATCH %s vs %s" % (sml, ml))
            for p in problems:
                print("  " + p)
            if shared_a != shared_b:
                for i in range(max(len(shared_a), len(shared_b))):
                    x = shared_a[i] if i < len(shared_a) else "-"
                    y = shared_b[i] if i < len(shared_b) else "-"
                    print("  %s %-30s %s" % ("  " if x == y else "!!", x, y))
        else:
            total += len(shared_b)
            dropped_total += len(dropped)
            print("ok   %s <-> %s (%d definitions, %d extra, %d not ported)"
                  % (sml, ml, len(shared_b), len(extra_set), len(dropped)))
    if write:
        with open(MANIFEST, "w") as f:
            f.write("# SML definitions the OCaml port in hol4/ocaml leaves out,\n"
                    "# per HOL4 source file.  Generated by\n"
                    "# scripts/check-hol4-mirror.py --write-manifest.\n")
            for line in new_manifest:
                f.write(line + "\n")
        print("wrote " + MANIFEST)
    print("%d files: %d mirrored definitions, %d not ported"
          % (len(PAIRS), total, dropped_total))
    return 1 if bad else 0

if __name__ == "__main__":
    sys.exit(main())
