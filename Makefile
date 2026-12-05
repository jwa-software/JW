# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# Build entry points for Principia.
#
#   make            build every theory and the test suite (default target)
#   make test       run the tests that execute, such as the extracted OCaml,
#                   and compare what the library assumes with what it may
#   make check      check every compiled module again with rocqchk, proof by
#                   proof; it takes minutes
#   make fmt        format the dune files
#   make fmt-check  report the dune files that are not formatted, changing none
#   make clean      remove the build directory
#   make opam       regenerate opam/rocq-principia.opam from dune-project
#   make deps       install the build dependencies and ocamlformat into the
#                   current opam switch
#
# Each command runs under `opam exec`, so that the dune and Rocq of the
# active switch are used whether or not the shell has been initialised with
# `opam env`.
OPAM_EXEC := opam exec --

.PHONY: build test check fmt fmt-check clean opam deps

build:
	$(OPAM_EXEC) dune build

test:
	$(OPAM_EXEC) dune test

# rocqchk comes with rocq-core, in its dependency rocq-runtime.
check:
	$(OPAM_EXEC) dune build @rocqchk

fmt:
	$(OPAM_EXEC) dune fmt || $(OPAM_EXEC) dune build @fmt

fmt-check:
	$(OPAM_EXEC) dune build @fmt

clean:
	$(OPAM_EXEC) dune clean

# dune 3.21 provides no @opam alias; the file is built by its path.
opam:
	$(OPAM_EXEC) dune build opam/rocq-principia.opam

# The dependencies are those declared in the generated opam file: dune,
# rocq-core, which also provides Ltac2, and ocamlformat at the version that
# .ocamlformat pins. ocamlformat is a development dependency, so only
# --with-dev-setup installs it, and that flag needs opam 2.2 or later.
deps:
	opam install --deps-only --with-dev-setup --yes ./opam/rocq-principia.opam
