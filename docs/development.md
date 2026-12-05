<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Development

How to build Principia from its repository, the commands that maintain it, and its test suite. To use the library in a project of your own, see [Usage](usage.md).

---

## From a fresh opam installation

The build needs an opam switch holding these packages, all from the default opam repository:

| Package | Version | What it provides |
|:---|:---|:---|
| `rocq-core` | 9.3 | The prover, and Ltac2, the language the tactics are written in |
| `dune` | 3.21 or later | The build |
| `ocaml` | whatever `rocq-core` asks for | The compiler both are built with |
| `ocamlformat` | 0.30.0 | The formatting of the OCaml files, which `make fmt-check` checks |

and opam 2.2 or later, for `make deps`. The versions tested are `rocq-core` 9.3.0, `dune` 3.23.1 and `ocaml` 5.4.1.

1. **Create a switch** and make it the active one:

   ```
   opam switch create Principia ocaml-base-compiler.5.4.1
   eval $(opam env --switch=Principia)
   ```

2. **Install the dependencies**, which `opam/rocq-principia.opam` declares:

   ```
   make deps
   ```

3. **Build the library and run its tests**:

   ```
   make
   make test
   ```

Every `make` target but `make deps` runs its command inside the switch through `opam exec`, so the shell need not have run `opam env` for those.

---

## Commands

| Command | What it does | When to use it |
|:---|:---|:---|
| `make` | Compiles every layer to `.vo` under `_build/default/theories/`, the test suite, and the library extracted to OCaml under `_build/default/extraction/`. Silent on success. | After any change to a `.v` or `dune` file. |
| `make test` | Runs the tests that execute: the extracted OCaml on known values. CI runs it after the build. | After `make`, before committing. |
| `opam exec -- dune build theories/Types` | Compiles one layer and the layers it depends on. | Iterating on a single layer. |
| `make opam` | Regenerates `opam/rocq-principia.opam` from `dune-project`, rewriting it in place. | After changing a field of `dune-project` that ends up in the opam file, such as the version or the dependencies. |
| `make fmt-check` | Prints the formatting diff of the `dune` and OCaml files without touching them; CI runs it. The OCaml files need the version of `ocamlformat` that `.ocamlformat` pins, which `make deps` installs. | Before committing, to see what `make fmt` would change. |
| `make fmt` | Reformats the `dune` and OCaml files in place. `.v` files are never touched. | When `make fmt-check` reports a diff you agree with. |
| `opam exec -- dune build @install` | Builds exactly what an opam installation of the package would build. | Before a release, as a self-check. |
| `make clean` | Deletes `_build/`. | When a build result looks stale or inconsistent. |
| `make deps` | Installs the dependencies declared in `opam/rocq-principia.opam` into the active switch, `ocamlformat` among them. Needs opam 2.2 or later. | Once, on a new switch, and again whenever another project has changed the version of one of them. |

---

## No prelude

Every theory is built with `-noinit`, so **Rocq's prelude is never loaded**: a file sees only what it requires by name. The library defines its own notations, connectives, equality and data types. The compiled plugins it uses are Rocq's own:

- **Ltac2**, the tactic engine, loaded by `theories/Tactic/Ltac.v`;
- **the literal reader** behind `Number Notation` and `String Notation`, loaded by `theories/Types/Literal/Literal.v`.

---

## Tests

`test/` is the theory `principia_test`, **not part of the library**: `make` builds it, an opam installation leaves it out.

- **One file per umbrella** (`TypesAll.v`, `CodingMachineAll.v`, etc.), each importing that umbrella alone. An umbrella defines nothing, so only an import in isolation shows whether it forwards everything it should.
- **The laws of `=` are named in full**, as `Identity.reflexivity` and `Identity.transitivity`, not as `refl` and `trans`. Those come from `Core.Tactic`, which a data umbrella does not forward, and a notation would find the law even where the umbrella fails to.
- **`TacticAll.v`** and **`CoreTacticAll.v`** check every form of every tactic, and every refusal with `Fail`.
