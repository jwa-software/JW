<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Principia
Library for Rocq

A general-purpose Rocq library in layers, under the logical root `Principia`. Import a layer with `From Principia Require Import <Layer>.All`, or everything with `From Principia Require Import All`.

---

## Install a release

Numbered releases are published as the opam package **`rocq-principia`** in the repository [`jwa-software/opam-repository`](https://github.com/jwa-software/opam-repository). Add it to your switch once, then install a version by its number:

```
opam repository add jwa-software git+https://github.com/jwa-software/opam-repository.git
opam install rocq-principia.0.17.0
```

[Changelog](CHANGELOG.md) lists what each version adds, changes and removes, from 0.4.2 on. [Usage](docs/usage.md) shows how a project of your own then declares the library and imports it. The sections below are for building Principia itself from this repository.

---

## Requirements

An opam switch holding these packages, all from the default opam repository:

| Package | Version | What it provides |
|:---|:---|:---|
| `rocq-core` | 9.3 | The prover, and Ltac2, the language the tactics are written in |
| `dune` | 3.21 or later | The build |
| `ocaml` | whatever `rocq-core` asks for | The compiler both are built with |
| `ocamlformat` | 0.30.0 | The formatting of the OCaml files, which `make fmt-check` checks |

and opam 2.2 or later, for `make deps`. The versions tested are `rocq-core` 9.3.0, `dune` 3.23.1 and `ocaml` 5.4.1. From a fresh opam installation:

```
opam switch create Principia ocaml-base-compiler.5.4.1
eval $(opam env --switch=Principia)
make deps
make
```

`make deps` installs what `opam/rocq-principia.opam` declares into the active switch. Every other `make` target runs its command inside the switch through `opam exec`, so the shell need not have run `opam env` for those.

---

## Building

| Command | What it does | When to use it |
|:---|:---|:---|
| `make` | Compiles every layer to `.vo` under `_build/default/theories/`, the test suite, and the library extracted to OCaml under `_build/default/extraction/`. Silent on success. | After any change to a `.v` or `dune` file. |
| `make test` | Runs the tests that execute: the extracted OCaml on known values. CI runs it after the build. | After `make`, before committing. |
| `opam exec -- dune build theories/Types` | Compiles one layer and the layers it depends on. | Iterating on a single layer. |
| `make opam` | Regenerates `opam/rocq-principia.opam` from `dune-project`, rewriting it in place. | After changing a field of `dune-project` that ends up in the opam file: version, depends, synopsis, description, authors, maintainers, license, source, tags. |
| `make fmt-check` | Prints the formatting diff of the `dune` and OCaml files without touching them; CI runs it. The OCaml files need `ocamlformat` 0.30.0, the version `.ocamlformat` pins, which `make deps` installs. | Before committing, to see what `make fmt` would change. |
| `make fmt` | Reformats the `dune` and OCaml files in place. `.v` files are never touched. | When `make fmt-check` reports a diff you agree with. |
| `opam exec -- dune build @install` | Builds exactly what an opam installation of the package would build. | Before a release, as a self-check. |
| `make clean` | Deletes `_build/`. | When a build result looks stale or inconsistent. |
| `make deps` | Installs the dependencies declared in `opam/rocq-principia.opam` into the active switch, `ocamlformat` among them. Needs opam 2.2 or later. | Once, on a new switch, and again whenever another project has changed the version of one of them. |

---

## No prelude

Every theory is built with `-noinit`, so **Rocq's prelude is never loaded**: a file sees only what it requires by name. The library defines its own notations, connectives, equality and data types, and requires nothing from `Corelib`. Two compiled plugins are used as they are:

- **Ltac2**, the tactic engine, loaded by `theories/Tactic/Ltac.v`;
- **the literal reader** behind `Number Notation` and `String Notation`, loaded by `theories/Types/Literal/Literal.v`.

---

## Documentation

- [Usage](docs/usage.md): installing the library and using it in a project of your own.
- [The tactic language](docs/tactic.md): Ltac2 with Rocq's own tactics hidden, and the tactics that take their place.
- [Algebra](docs/algebra.md): the fourteen classes from `Magma` to `Ring` and the tropical semiring `Tropical.Semi.Ring`, what each one says, the instances the library declares and how a proof uses them.
- [Relations](docs/relations.md): the properties of a relation from `Reflexive` to `Trichotomous`, `Equivalence`, and `WF` with the recursion that goes down a relation.
- [Order](docs/order.md): the five order classes, `Order.Pre` among them, and `Ordered`, through which a data type gets its `<`, `<=`, `min` and `max`.
- [Lattice](docs/lattice.md): lattices over a preorder with their laws up to `Lattice.Equivalent`, the notations `[=` and `[[`, the bounded, the distributive and the complete lattices, the instances of the ordered types, `Bool`, `Kleene3`, `Menge.Sorted`, `Bag.Sorted` and `Menge.Predicate`, the divisibility lattice of `Nat0`, passed by name, the Knaster-Tarski fixed-point theorem, and the completeness of `Bool` and of divisibility, which `Axioms` proves classically.
- [Base types](docs/base.md): `Empty`, `Unit`, `Bool`, `Comparison`, and `Kleene3`, the strong three-valued logic of Kleene, with their operations and laws.
- [Numbers](docs/numbers.md): the number types, their conversions, arithmetic and literals, the tests of divisibility, parity and coprimality, the least common multiple, the primes, the Fibonacci numbers, and the fast rationals in lowest terms, written as decimals.
- [Machine units](docs/machine.md): `Bit`, `Byte`, the words `Word.W16` to `Word.W128` with each architecture's names for them, the fixed-width integers `U8` to `U64` and `I8` to `I64`, with their division and the conversions between widths, and the IEEE 754 floating-point numbers `F32` and `F64`, with their rounding, arithmetic, square root and comparisons.
- [Text](docs/text.md): the characters `Ascii` and `Utf8`, the strings `Ascii.String` and `Utf8.String`, their order and case, the code points of `Utf8`, indexing and substrings of the strings, and how a string literal is read.
- [Calendar](docs/calendar.md): the months, the weekdays, the proleptic Gregorian `Date` that can only hold a real date, the leap rule, the day number counted from 0001-01-01 and back, the weekday of a date, the order of dates, day, month and year arithmetic, the Unix day, and the ISO 8601 week date.
- [Collections](docs/collections.md): the containers `List`, `List.Plus` and `Tree.Binary`, their operations and laws, the conversions to `List`, the search tree `Tree.Bst`, the balanced search tree `Tree.Avl`, the set `Menge.Sorted`, the set `Menge.Predicate` given by a proposition, the map `Map.Sorted`, the bag `Bag.Sorted`, the directed graph `Graph.Directed`, the interval `Interval`, the ranges `Range` and `Range.Inclusive`, and the interfaces `Functor`, `Monad`, `Sized`, `Container`, `Iterator` and `Iterable`.
- [Result](docs/result.md): `Result`, a value or an error, with `map`, `map.error`, `bind` and the conversions to and from `Option`, their laws, its equality and its `Functor` and `Monad` instances.
- [Assignment](docs/assignment.md): `Assignment`, a key given a value, written `[k := v]`, and McCarthy's `store` and `select` on functions with the laws of the theory of arrays
- [JSON](docs/json.md): `Json`, a JSON value with numbers as exact decimals and objects as ordered lists of members, its accessors, the lookup of a member by name, the selection of a part by a path, and induction, its equality, the generator that writes it as JSON text, and the parser that reads it back or says why and where it refuses, in two forms: `convert.from.utf8.string` by descent on the text, and `convert.from.utf8.string.fast` on fuel, the faster to compute in Rocq. Their laws: the two give every text the same answer, they read back every text the generator writes, and the fuel never runs out.
- [Extraction](docs/extraction.md): the library extracted to OCaml, what the extracted code looks like, and the test that runs it.
- [Layout](docs/layout.md): the layers, their directories and what each depends on.

---

## Tests

`test/` is the theory `principia_test`, **not part of the library**: `make` builds it, an opam installation leaves it out.

- **One file per umbrella** (`TypesAll.v`, `CodingMachineAll.v`, ...), each importing that umbrella alone. An umbrella defines nothing, so only an import in isolation shows whether it forwards everything it should.
- **The laws of `=` are named in full**, as `Identity.reflexivity` and `Identity.transitivity`, not as `refl` and `trans`. Those come from `Core.Tactic`, which a data umbrella does not forward, and a notation would find the law even where the umbrella fails to.
- **`TacticAll.v`** and **`CoreTacticAll.v`** check every form of every tactic, and every refusal with `Fail`.

---

## License

Principia is licensed under the **PolyForm Noncommercial License 1.0.0** ([`LICENSE`](LICENSE)), and is available under a **commercial license** ([`COMMERCIAL.md`](COMMERCIAL.md)).

- **Free for any noncommercial purpose:** research, teaching, study and personal projects, and any use by an educational institution or a public research organization, whatever its funding. You may change Principia and build on it, and your own work may take any license; the part of Principia in it keeps these terms and the `Required Notice:` line at the top of [`LICENSE`](LICENSE).
- **Commercial use needs a commercial license.** Write to [licensing@junzhewang.de](mailto:licensing@junzhewang.de).
