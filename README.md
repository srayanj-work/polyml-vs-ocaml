# polyml-vs-ocaml

How much faster (or slower) would a HOL4-style theorem prover be in OCaml
than on Poly/ML? This repo measures one well-defined slice of that question:
**the logical kernel, replaying real HOL4 proofs**, written twice as near-
identical code in Standard ML (compiled with Poly/ML) and OCaml.

```
HOL4 (vendor/HOL, --trknl) ──> .tr.gz proof dumps ──pft.sh──> *.pft
                                                               │
                         ┌─────────────────────────────────────┴───────┐
                         ▼                                             ▼
              sml/   (Poly/ML, polyc)                    ocaml/  (ocamlopt -O3, flambda)
              same kernel, same reader                   same kernel, same reader
                         │                                             │
                         └──────── identical stdout digest? ───────────┘
                                         then: time + RSS
```

## Why the kernel, and why two copies of the same code

A port of all of HOL4 is too expensive to be the experiment. The kernel is
where LCF-style provers spend a large share of their time on term
construction, substitution, alpha-equivalence and hypothesis-set operations,
which stress allocation and GC in very ML-typical ways. HOL4 can record
every primitive inference (the `--trknl` tracing kernel) and export it in a
portable format (PFT), so both kernels can replay the *same* real inferences.

To isolate the compiler and runtime from the program, the two implementations
are written to be translations of each other, not idiomatic rewrites:

- The files correspond one to one (`sml/X.sml` ↔ `ocaml/X.ml`) and define the
  same functions in the same order. `scripts/check-mirror.py` enforces this,
  and it runs in `make test`.
- Only language primitives are used: algebraic datatypes, lists, arrays, refs,
  strings and exceptions. Neither side uses library maps, sets or hashtables.
  `strtab` is a small hand-written hash table, the same in both languages.
- The algorithms are the same: locally-nameless terms, sorted-list hypothesis
  sets, and the `Unchanged`-exception sharing trick in substitution. Both use
  curried functions, explicit `type_eq`/`term_compare` instead of polymorphic
  equality, and explicit `let` sequencing of every read, because OCaml
  evaluates function arguments right to left.

### Differences that remain (by necessity)

| | Poly/ML (SML) | OCaml |
|---|---|---|
| pointer equality (aconv fast path) | `PolyML.pointerEq` | `==` |
| `int` | arbitrary precision (HOL4 uses it) | 63-bit; hash arithmetic stays below 2^51, so results agree |
| string compare | `String.compare` returns `order`, wrapped to int | returns int |
| file buffer | `Word8Vector` | `string` |
| CPU timer | `Timer.checkCPUTimer` (all threads) | `Sys.time` |
| handlers | `(e) handle Unchanged => …` | `try e with Unchanged -> …` |
| compiler flags | `polyc` defaults | `-O3` (flambda) |

## The kernel

`sml/kernel.sml` / `ocaml/kernel.ml` implement the rule semantics of HOL4's
standard kernel (`src/thm/std-thm.ML`), including definitions (`DEF_SPEC`,
`DEF_SPEC_GEN`, `DEF_TYOP`) and the registration and check of the `bool`
constants. The replay logic in `pft.*` follows HOL4's `PFTReplay.sml`.
Differences from the real HOL4 kernel:

- No explicit substitutions (`Clos`): `Specialize` is the same as `SPEC`, and
  `Beta` reduces eagerly.
- `COMPUTE`/`COMPUTE_INIT` (cv evaluation) are not implemented, so replay
  stops at the first theory that uses `cv` computation. `deductAntisym` is
  rejected, as in HOL4's own PFT replayer.
- There are no tags/oracles, no theory segments, and no name-retirement of
  constants. Redefining a constant is an error.

The result is a faithful *workload* of real HOL4 inferences, not HOL4's exact
kernel code. The benchmark measures ML implementations on HOL kernel work.

## HOL4's own replayer, and an OCaml port of it

The second pair of replayers removes that caveat. One runs HOL4's real code,
and the other is an OCaml translation of that same code:

- `replay-hol4-poly` is HOL4's own `PFTReplay` on HOL4's standard kernel
  (`src/0`, `src/thm/std-thm.ML`), compiled by Poly/ML from `vendor/HOL`
  without changes. `scripts/build-hol4-replay.sh` builds a copy of HOL4 with
  the stock kernel, up to `src/postkernel/prooftrace`. It loads `PFTReplay` in
  `hol run --poly` and exports a native binary with the driver
  `hol4/poly/main.sml`, as HOL4's `tools-poly/execompile.ML` does.
- `replay-hol4-ocaml` is `hol4/ocaml/`: a file-by-file port of the 24 HOL4
  source files that replay needs. These are the files HOL4's own MLton build
  of the replayer compiles (`prooftrace/pft-replay.mlb`): Term (`Clos`
  explicit substitutions included), Type, Subst, std-thm, KernelSig, Tag,
  Dep, Table/Symtab, Redblackset/map, Binarymap, Listsort, PFTReader and
  PFTReplay. Its driver `hol4/ocaml/main.ml` mirrors the SML one.

How the translation stays faithful:

- `scripts/check-hol4-mirror.py`, run by `make test-hol4`, lists each pair's
  definitions and checks that every definition they share appears in the same
  order. OCaml-only helpers must be declared in the script. Every HOL4
  definition the port leaves out is recorded in
  `scripts/hol4-mirror-not-ported.txt`, so a newly dropped definition, or a
  change to HOL4, fails the check (`--write-manifest` records a deliberate
  change). An SML name is compared with its first letter lower-cased, because
  OCaml values can't start with a capital (`ASSUME` becomes `aSSUME`).
- Where HOL4 uses SML's polymorphic `=` on terms or types, the port calls
  explicit equality functions (`eq_term`, `eq_hol_type`). These include the
  pointer-equality fast path that Poly/ML compiles into datatype equality
  (`TYPEIDCODE.sml`), which OCaml's `=` lacks.
- SML evaluates arguments left to right. Wherever two subexpressions could
  raise different errors, or read the input stream, the port binds them in
  that order with `let`.

What the port leaves out:

- `COMPUTE`/`COMPUTE_INIT`. `Compute.sml` needs HOL4's arbitrary-precision
  `Arbnum`, so the port fails on these opcodes. The default theories don't
  use them.
- `Context` is reduced to one global context. HOL4's per-thread pins,
  snapshot/restore and locks are gone. The two cheap tests HOL4 makes on
  every signature read are kept.
- Loading theory files, theorem printing, oracles/`mk_thm`, and dependency
  saving. None of these is reachable from replay.

Checks (`make test-hol4`): all four replayers must print the same summary
on the fixtures, the synthetic trace and the real HOL4 traces (16 theories,
1589 theorems). HOL4's replayer and its port must also agree byte for byte
on every failure. They report each unsound fixture with the same HOL4 error,
for example `error HOL_ERR Thm.TRANS:  (in trans_mismatch.pft)`. There is
one difference across the families, and it is expected: HOL4 accepts
`bad/redefine_const`, because redefining a constant retires the old one, and
the small kernels reject it.

Local results (WSL2, 32 cores, best of 10; real traces are `make traces`
defaults; synthetic is `pftgen.py synth 2000 40`, best of 5):

| replayer | HOL4 traces: wall / CPU / RSS | synthetic: wall / CPU / RSS |
|---|---|---|
| small kernel, Poly/ML | 0.50 s / 1.90 s / 158 MB | 8.63 s / 12.19 s / 654 MB |
| small kernel, OCaml | 0.40 s / 0.38 s / 84 MB | 5.67 s / 5.27 s / 132 MB |
| HOL4 PFTReplay, Poly/ML | 0.86 s / 2.45 s / 234 MB | 3.66 s / 6.07 s / 389 MB |
| HOL4 PFTReplay port, OCaml | 0.68 s / 0.67 s / 99 MB | 2.70 s / 2.15 s / 99 MB |

With one GC thread (`replay-hol4-poly --gcthreads=1 …`), HOL4 on Poly/ML takes
1.5–1.9 s on the HOL4 traces (1.15 s with `--minheap=512M`), against 0.67 s
for the port. "CPU" is in-process replay time. "Wall" also counts start-up
and computing the digest.

## Running

You need Poly/ML (`polyc` on `PATH`), OCaml 5.5.2 (ideally flambda) and
Python 3.

```sh
make            # _build/replay-poly, _build/replay-ocaml
make test       # mirror check, then: valid traces agree; 12 unsound traces rejected
make bench-synth                     # synthetic kernel workload (no HOL4 needed)
make bench-synth SYNTH_N=3000 SYNTH_ROUNDS=60 BENCH_RUNS=5
```

Real HOL4 theorems (slow the first time: builds a tracing Poly/ML and HOL4):

```sh
git submodule update --init vendor/HOL
make traces     # -> _build/traces/*.pft + order
make bench-hol  # -> _build/results/hol4.md
```

HOL4's own replayer and the OCaml port of it (builds a stock-kernel copy of
HOL4 the first time, a few minutes):

```sh
make hol4        # _build/replay-hol4-poly, _build/replay-hol4-ocaml
make test-hol4   # mirror check against vendor/HOL, then all four replayers agree
make bench-hol4  # all four on the HOL4 traces -> _build/results/hol4-all.md
```

`scripts/test.sh` and `scripts/bench.sh` take the replayers to compare in
`IMPLS` (default `poly ocaml`), e.g.
`IMPLS="hol4-poly hol4-ocaml" scripts/bench.sh synth _build _build/synth.pft`.
Without opam, `scripts/build-ocaml.sh PREFIX` builds the pinned OCaml with
flambda.

The default theories are the core chain `bool` … `numeral`, which needs no
`COMPUTE`. `scripts/gen-traces.sh POLY OUT thy1 thy2 …` picks others.

You don't list dependencies yourself. HOL4 theories LOAD theorems from
theories that are not their declared parents: `relation`, for example, uses
the metis/meson `*Context` theories through their libraries. So
`gen-traces.sh` scans each emitted trace with `scripts/pft-deps.py` and adds
every theory it loads from, until nothing is missing. It then writes
`OUT/order` in dependency order (`tsort`). The scan matches the LOAD encoding
rather than decoding every opcode, so it can over-report. Names count only if
HOL4 built a trace for that theory, and a dependency that was really missed
still makes replay fail with `LOAD: not found`.

Traces come from `vendor/HOL`, pinned in `pins.json` to the revision tested by
[candle-self-verification](https://github.com/dnezam/candle-self-verification).
They need the [digama0/polyml](https://github.com/digama0/polyml) fork, which
provides `PolyML.exportSmallToFD`, and is checked by hash. That fork is used
only to *produce* traces. The benchmark itself runs on stock Poly/ML.

The replayers print a deterministic summary to stdout: command count (small
kernels only), saved theorems, and an alpha-invariant digest of every saved
sequent. The digest combines hypotheses and theorem names in sorted order, so
it doesn't depend on any kernel's internal orders and is the same for all
four replayers. They print timing to stderr. `bench.sh` refuses to report
numbers unless every replayer exits 0 with the same summary.

On failure, a replayer prints the reason and where it happened, then exits 1:

```
error kernel: TRANS: middle terms differ (in trans_mismatch.pft at command 160)
error pft: LOAD: not found: folMappingContext$RESOLUTION (in relation.pft at command 190)
```

`kernel:` is a rejected inference. `pft:` is a malformed or incomplete trace,
such as a missing dependency. `exception:` is any other ML exception. When the
replayers fail or disagree, `bench.sh` writes both outputs and exit codes to
`_build/results/LABEL.md`, under the heading `FAILED (no timings)`, and exits 1.

## CI

- `.github/workflows/ci.yml` runs on every push and PR. It builds Poly/ML
  5.9.2 (cached) and OCaml 5.5.2+flambda, then runs `make test`, then
  `make test-port`. That target runs the HOL4 mirror check and checks the
  OCaml port of HOL4's replayer against the small kernels, without building
  HOL4. Last comes a small synthetic benchmark; the results go to the job
  summary. The comparison with HOL4's own replayer (`make test-hol4`) runs
  in `bench.yml`.
- `.github/workflows/bench.yml` runs weekly or on manual dispatch
  (`gh workflow run bench-hol4`, with optional `theories` and `runs` inputs).
  It generates HOL4 traces, runs `make bench-hol`, and writes the report to the
  job summary even when the benchmark fails. It uploads two artifacts:
  `bench-hol4` (`_build/results/`) and `hol4-traces` (the `.pft` files and
  `order`). Traces are cached on `pins.json`, the generator scripts and the
  theory list. Only the first run, or a change to one of those, rebuilds
  HOL4 (several minutes on a 4-core runner).

To reproduce a CI failure locally, without building HOL4:

```sh
gh run download RUN_ID -n hol4-traces -D _build/traces
make bench-hol
```

## Reading the numbers

- Compare **wall time** first. Poly/ML's GC is parallel, so its CPU time can
  exceed wall time.
- Peak RSS differs mainly because of heap-sizing policy. Re-run with tuned
  GCs (`OCAMLRUNPARAM=s=…,o=…` for OCaml; `--minheap`/`--gcthreads` for the
  Poly/ML binary) before drawing conclusions.
- WSL2 and shared CI runners are noisy. Use bare-metal Linux for final
  numbers.
- The kernel is only part of HOL4's cost. A port decision also depends on
  things this repo does not measure: the simplifier and decision procedures,
  parsing and pretty-printing, Poly/ML heap images (`PolyML.export`), for
  which OCaml has no equivalent, the interactive toplevel (OCaml's REPL is
  bytecode), and the ecosystem built on HOL4, such as CakeML.

## Layout

```
sml/        Poly/ML implementation (strtab, kernel, pft, main; build.sml for polyc)
ocaml/      OCaml mirror of the same four files
hol4/poly/  driver for HOL4's own PFTReplay (main.sml) and its export script
hol4/ocaml/ OCaml port of HOL4's kernel + PFTReplay, one file per HOL4 source
scripts/    pftgen.py (fixtures/synthetic traces), test.sh, bench.sh,
            check-mirror.py, check-hol4-mirror.py (+ hol4-mirror-not-ported.txt),
            gen-traces.sh, pft-deps.py, build-*.sh, pin.sh
vendor/HOL  HOL4 submodule (trace source, and HOL4's replayer), pinned in pins.json
```
