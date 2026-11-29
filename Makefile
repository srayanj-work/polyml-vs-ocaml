POLYC    ?= polyc
OCAMLOPT ?= ocamlopt
PYTHON   ?= python3
BUILD    ?= _build

# -O3 only means something (and is only accepted quietly) under flambda.
FLAMBDA    := $(shell $(OCAMLOPT) -config-var flambda 2>/dev/null)
OCAMLFLAGS ?= $(if $(filter true,$(FLAMBDA)),-O3,) \
              -w +a-4-9-40-41-42-44-45-70
OCAML_SRCS := strtab.ml kernel.ml pft.ml main.ml
SML_SRCS   := $(wildcard sml/*.sml)

# OCaml port of HOL4's own kernel and PFTReplay (hol4/ocaml), in link order.
HOL4_ML_SRCS := portable.ml feedback.ml lib.ml redblackset.ml holset.ml \
                redblackmap.ml binarymap.ml listsort.ml table.ml symtab.ml \
                lexis.ml nonce.ml dep.ml tag.ml count.ml kernelSig.ml \
                type_dtype.ml context.ml subst.ml kernelTypes.ml type.ml \
                term.ml thm.ml pFTReader.ml pFTReplay.ml main.ml

# Where HOL4-derived traces live (see scripts/gen-traces.sh).
TRACES ?= $(BUILD)/traces

# HOL4's own replayer on Poly/ML and our OCaml port of it.  They are only
# ever compared with each other, never with the small kernels above.
HOL4_IMPLS := hol4-poly hol4-ocaml

.PHONY: all hol4 test test-hol4 test-port bench-synth bench-hol bench-hol4 traces clean

all: $(BUILD)/replay-poly $(BUILD)/replay-ocaml

$(BUILD)/replay-poly: $(SML_SRCS)
	@mkdir -p $(BUILD)
	cd sml && $(POLYC) -o ../$@ build.sml

$(BUILD)/replay-ocaml: $(addprefix ocaml/,$(OCAML_SRCS))
	@mkdir -p $(BUILD)/ocaml
	cp $^ $(BUILD)/ocaml/
	cd $(BUILD)/ocaml && $(OCAMLOPT) $(OCAMLFLAGS) $(OCAML_SRCS) -o ../replay-ocaml

test: all
	$(PYTHON) scripts/check-mirror.py
	scripts/test.sh $(BUILD)

# HOL4's own PFTReplay on Poly/ML (builds a copy of vendor/HOL's standard
# kernel the first time) and the OCaml port of it.
hol4: $(BUILD)/replay-hol4-poly $(BUILD)/replay-hol4-ocaml

$(BUILD)/replay-hol4-poly: hol4/poly/main.sml hol4/poly/build.sml
	scripts/build-hol4-replay.sh $(BUILD)

$(BUILD)/replay-hol4-ocaml: $(addprefix hol4/ocaml/,$(HOL4_ML_SRCS))
	@mkdir -p $(BUILD)/hol4-ocaml
	cp $^ $(BUILD)/hol4-ocaml/
	cd $(BUILD)/hol4-ocaml && $(OCAMLOPT) $(OCAMLFLAGS) $(HOL4_ML_SRCS) -o ../replay-hol4-ocaml

# The port mirrors vendor/HOL definition by definition, and it must print
# exactly what HOL4's own replayer prints on every trace.
test-hol4: hol4
	$(PYTHON) scripts/check-hol4-mirror.py
	IMPLS="$(HOL4_IMPLS)" TRACES=$(TRACES) scripts/test.sh $(BUILD)

# Without building HOL4 (CI on every push): the mirror check, which only
# reads vendor/HOL sources, and the port alone on the fixtures, which must
# give HOL4's verdicts.  The comparison with HOL4's replayer is test-hol4.
test-port: $(BUILD)/replay-hol4-ocaml
	$(PYTHON) scripts/check-hol4-mirror.py
	IMPLS="hol4-ocaml" scripts/test.sh $(BUILD)

# Kernel-heavy synthetic workload; no HOL4 needed.
SYNTH_N      ?= 2000
SYNTH_ROUNDS ?= 40
bench-synth: all
	$(PYTHON) scripts/pftgen.py synth $(BUILD)/synth.pft $(SYNTH_N) $(SYNTH_ROUNDS)
	scripts/bench.sh synth $(BUILD) $(BUILD)/synth.pft

# Real HOL4 theories; run `make traces` (slow) first.
bench-hol: all
	scripts/bench.sh hol4 $(BUILD) $$(sed 's|^|$(TRACES)/|' $(TRACES)/order)

# HOL4's own replayer (Poly/ML) vs its OCaml port on the real HOL4 traces.
bench-hol4: hol4
	IMPLS="$(HOL4_IMPLS)" scripts/bench.sh hol4-port $(BUILD) \
	  $$(sed 's|^|$(TRACES)/|' $(TRACES)/order)

TRACING_POLY ?= $(abspath $(BUILD)/poly-tracing)
traces:
	test -x $(TRACING_POLY)/bin/poly || scripts/build-tracing-poly.sh $(TRACING_POLY)
	scripts/gen-traces.sh $(TRACING_POLY) $(TRACES)

clean:
	rm -rf $(BUILD)/replay-poly $(BUILD)/replay-ocaml $(BUILD)/ocaml \
	       $(BUILD)/replay-hol4-ocaml $(BUILD)/hol4-ocaml \
	       $(BUILD)/*.pft $(BUILD)/bad $(BUILD)/results
