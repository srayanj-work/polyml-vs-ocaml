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

# Where HOL4-derived traces live (see scripts/gen-traces.sh).
TRACES ?= $(BUILD)/traces

.PHONY: all test bench-synth bench-hol traces clean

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

# Kernel-heavy synthetic workload; no HOL4 needed.
SYNTH_N      ?= 2000
SYNTH_ROUNDS ?= 40
bench-synth: all
	$(PYTHON) scripts/pftgen.py synth $(BUILD)/synth.pft $(SYNTH_N) $(SYNTH_ROUNDS)
	scripts/bench.sh synth $(BUILD) $(BUILD)/synth.pft

# Real HOL4 theories; run `make traces` (slow) first.
bench-hol: all
	scripts/bench.sh hol4 $(BUILD) $$(sed 's|^|$(TRACES)/|' $(TRACES)/order)

TRACING_POLY ?= $(abspath $(BUILD)/poly-tracing)
traces:
	test -x $(TRACING_POLY)/bin/poly || scripts/build-tracing-poly.sh $(TRACING_POLY)
	scripts/gen-traces.sh $(TRACING_POLY) $(TRACES)

clean:
	rm -rf $(BUILD)/replay-poly $(BUILD)/replay-ocaml $(BUILD)/ocaml \
	       $(BUILD)/*.pft $(BUILD)/bad $(BUILD)/results
