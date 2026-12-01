<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Layout

The library lives under `theories/`, **one directory per layer**. Each layer:

- is one dune theory under the logical root `JW`: `theories/Data/` is `JW.Data`;
- has an umbrella module `All` that re-exports the whole layer;
- lists `Ltac2` among its dependencies.

---

## The layers

| Layer | Purpose | Depends on |
|:---|:---|:---|
| `JW.Dialect` | The tactic language: Ltac2 with Rocq's tactic syntax hidden, and the tactics that name no definition of the library | -- |
| `JW.Core` | Base definitions, notations, the connectives and equality, the instance hint database and the minimal lemmas everything else shares | Dialect |
| `JW.Tactics` | Tactics that apply the laws of Core: the rules of inference by name, the laws of `=` as terms, witnesses | Dialect, Core |
| `JW.Algebra` | Algebraic structures, from semigroups to rings, and their theory | Dialect, Core |
| `JW.Relation` | Orders, well-founded and equivalence relations | Dialect, Core, Tactics |
| `JW.Data` | Concrete data types: the base types, the type formers, the type classes they instantiate, the numbers, the machine units, the collections, text, the calendar, serialization, and the operations derived from algebraic structures | Dialect, Core, Tactics, Algebra, Relation |
| `JW.Assumption` | Axioms: classical principles, extensionality, decidability; the layer holds only its umbrella | Dialect, Core |
| `JW.All` | `From JW Require Import All` brings in every layer except Assumption | every layer but Assumption |

**`Assumption` is the only layer that may introduce axioms**, and no other layer depends on it, so everything else stays axiom-free under `Print Assumptions`, the command its name is taken from. Import it explicitly, with `From JW Require Import Assumption.All`, when a development needs it.

---

## Beside the layers

Two directories sit beside `theories/` and are not part of the library: an opam installation leaves both out.

| Directory | Holds |
|:---|:---|
| `test/` | The theory `jw_test`: one file per umbrella, each importing that umbrella alone, and `TacticsAll.v` for the tactics |
| `extraction/` | `Extract.v`, which extracts the computing modules of `Data` to OCaml, and `extraction_test.ml`, which runs the result; see [Extraction](extraction.md) |

---

## Groups inside a layer

In `Core`, `Relation` and `Data`, whose `dune` files carry `(include_subdirs qualified)`, a subdirectory groups related modules and **becomes a segment of the module path**: `theories/Core/Logic/Conjunction.v` is `JW.Core.Logic.Conjunction`. Each group has its own umbrella, such as `From JW Require Import Core.Logic.All`.

| Group | Holds |
|:---|:---|
| `Core/Logic/` | The connectives, `Verum`, `Falsum`, `forsome` and the syllogisms |
| `Relation/Order/` | The order classes |
| `Data/Base/` | The types built from no other type: `Empty`, `Unit`, `Bool`, `Comparison`, `Kleene3` |
| `Data/Calendar/` | `Month`, the twelve months, and `Weekday`, the seven days of the week, kept with the calendars rather than in `Data/Base/` |
| `Data/Calendar/Gregorian/` | `Date`, a date of the proleptic Gregorian calendar, and `IsoWeekDate`, the same day as an ISO 8601 week date |
| `Data/Collection/` | `List`, `NonEmptyList`, the tree family in `Tree.v`: `Tree.Binary`, `Tree.Bst`, the search tree over `Tree.Binary`, and `Tree.Avl`, the balanced search tree; `Menge.Sorted` in `Menge.v`, a set held in an AVL tree, and `Map.Sorted` in `Map.v`, a map held in an AVL tree of pairs, with `Map.Annotated` |
| `Data/Derived/` | Operations derived from an algebraic structure: `Power`, an element combined with itself under an operation, and `Support`, whether a value of a semiring differs from `zero` |
| `Data/Former/` | The type formers, which build a type from other types: `Option`, `Product`, `Coproduct`, `Result`, the dependent `Sigma`, and `Assert`, the proposition a `Bool` reads as |
| `Data/Literal/` | `Literal`, the reader behind `Number Notation` and `String Notation`, and `Numeral`, the digit types a number literal is read into |
| `Data/Machine/` | The fixed-width units a machine stores: `Bit`, `Byte`, `HWord`, `Word`, `DWord`, `QWord`, `Modular`, `Signed` and `Unsigned`, the laws the integers below share, and `Endian`, the byte order of a word |
| `Data/Machine/Signed/` | The signed integers `I8` to `I64`, each an instance of `Signed` |
| `Data/Machine/Unsigned/` | The unsigned integers `U8` to `U64`, each an instance of `Unsigned` |
| `Data/Number/` | `Nat`, `Nat0`, `Integer`, `Rational`; `Data.Number.All` also forwards `Numeral` |
| `Data/Number/Binary/` | `Bin`, `Bin0`, `SignedBin`, also forwarded by `Data.Number.All` |
| `Data/Serialization/` | The formats a value is written in as text and read back from: `Json` |
| `Data/Text/` | The text types: `SourceByte`, the byte a string literal arrives in, `Ascii` and `AsciiStr`, `Utf8` and `Utf8Str` |
| `Data/Typeclass/` | The type classes of `Data`: `Comparable` and `Discernible`, which order and tell apart the values of a type, and `Functor`, `Monad`, `Membership` and `Sized`, which describe a container; `Data.Collection.All` also forwards the four container classes |
