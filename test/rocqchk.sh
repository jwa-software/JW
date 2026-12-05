#!/bin/sh
# SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
# SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0

# Runs rocqchk, the checker that Rocq ships apart from its compiler, on the
# compiled theories.
#
#   rocqchk.sh summary <theories> <umbrella> <layer> ...
#   rocqchk.sh check   <theories> <layer> ...
#
# <theories> is the directory that holds the compiled layers, and each
# <layer> one of its folders: Tactic, Core, Algebra, Relation, Types, Coding,
# Axioms, All.
#
# summary loads the module <umbrella> and all it depends on without checking
# them, and prints what the whole of it assumes: the axioms, and the
# constants and types accepted with a check of the kernel turned off. It
# fails when a module of a layer named is not among those loaded, so that no
# file escapes the summary. It takes a fraction of a second.
#
# check has rocqchk check every module of the layers named again, proof by
# proof, and prints the same summary. It takes minutes.
set -eu

mode=$1
theories=$2
shift 2

# The logical path of a layer: the folder All holds the root itself.
logical() {
  if [ "$1" = All ]; then echo Principia; else echo "Principia.$1"; fi
}

# The modules of the layers named, one per line.
modules() {
  for layer in "$@"; do
    prefix=$(logical "$layer")
    (cd "$theories/$layer" && find . -name '*.vo' | sort) \
      | sed "s|^\./||; s|\.vo\$||; s|/|.|g; s|^|$prefix.|"
  done
}

paths=
for layer in Tactic Core Algebra Relation Types Coding Axioms All; do
  paths="$paths -R $theories/$layer $(logical "$layer")"
done

# rocqchk writes its summary where it writes its warnings, so both streams
# are read; what stands before the summary is shown only on a failure.
summary() {
  sed -n '/^\* /,$p' | sed '/^ *$/d'
}

case $mode in
  summary)
    umbrella=$1
    shift
    # shellcheck disable=SC2086
    if ! output=$(rocqchk -o $paths -norec "$umbrella" 2>&1); then
      echo "$output" >&2
      exit 1
    fi
    for module in $(modules "$@"); do
      if [ "$module" != "$umbrella" ] \
        && ! echo "$output" | grep -q -x "Admitting library: $module"; then
        echo "rocqchk.sh: $umbrella does not load $module, so the summary leaves it out" >&2
        exit 1
      fi
    done
    echo "$output" | summary
    ;;
  check)
    # shellcheck disable=SC2046,SC2086
    if ! output=$(rocqchk -silent -o $paths $(modules "$@") 2>&1); then
      echo "$output" >&2
      exit 1
    fi
    echo "$output" | summary
    ;;
  *)
    echo "rocqchk.sh: the mode is summary or check, not $mode" >&2
    exit 2
    ;;
esac
