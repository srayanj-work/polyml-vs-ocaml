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

`scripts/gen-traces.sh POLY OUT thy1 thy2 …` picks other theories. Any theory
they LOAD theorems from is added automatically (HOL4 theories use theorems
from non-parent theories; `relation`, for example, needs the metis/meson
`*Context` theories), and `OUT/order` is sorted by dependency. Traces come from `vendor/HOL`, pinned in `pins.json` to the
revision tested by
[candle-self-verification](https://github.com/dnezam/candle-self-verification).
They need the [digama0/polyml](https://github.com/digama0/polyml) fork, which
provides `PolyML.exportSmallToFD`, and is checked by hash. That fork is used
only to *produce* traces. The benchmark itself runs on stock Poly/ML.

The replayers print a deterministic summary to stdout: command count, saved
theorems, and an alpha-invariant digest of every saved sequent. They print
timing to stderr. `bench.sh` refuses to report numbers unless the two stdouts
are identical.

## CI

- `.github/workflows/ci.yml` runs on every push and PR. It builds Poly/ML
  5.9.2 (cached) and OCaml 5.5.2+flambda, then runs `make test` and a small
  synthetic benchmark. The results go to the job summary.
- `.github/workflows/bench.yml` runs weekly or on manual dispatch. It
  generates HOL4 traces (cached by pins), runs `make bench-hol`, and uploads
  `_build/results/`. The first run builds HOL4 on a 4-core runner, which takes
  hours; later runs reuse the cache.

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
scripts/    pftgen.py (fixtures/synthetic traces), test.sh, bench.sh,
            check-mirror.py, gen-traces.sh, pft-deps.py, build-*.sh, pin.sh
vendor/HOL  HOL4 submodule (trace source), pinned in pins.json
```
