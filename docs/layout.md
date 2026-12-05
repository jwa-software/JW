<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Layout

The library lives under `theories/`, **one directory per layer**. Each layer:

- is one dune theory under the logical root `Principia`: `theories/Types/` is `Principia.Types`;
- has an umbrella module `All` that re-exports the whole layer;
- lists `Ltac2` among its dependencies.

---

## The layers

| Layer | Purpose | Depends on |
|:---|:---|:---|
| `Principia.Tactic` | The tactic language: Ltac2 with Rocq's tactic syntax hidden, and the tactics that name no definition of the library | -- |
| `Principia.Core` | Base definitions, notations, the connectives and equality, the instance hint database and the minimal lemmas everything else shares; in `Core.Tactic`, the tactics that apply these laws: the rules of inference by name, the laws of `=` as terms, witnesses | Tactic |
| `Principia.Algebra` | Algebraic structures, from semigroups to rings, and their theory | Tactic, Core |
| `Principia.Relation` | Orders, lattices, well-founded and equivalence relations | Tactic, Core, Algebra |
| `Principia.Types` | The types and their theory: the base types, the type formers, the type classes they instantiate, the numbers, the collections, the literals, and the operations derived from algebraic structures | Tactic, Core, Algebra, Relation |
| `Principia.Coding` | The encodings of values: numbers in fixed widths, characters in ASCII and UTF-8, a day as a Gregorian or ISO week date, a value as JSON text, and the structures a program knows by name, tuples and arrays | Tactic, Core, Algebra, Relation, Types |
| `Principia.Axioms` | Classical logic: the axiom `Classical.excluded.middle`, the laws that follow from it, among them the completeness of two lattices, and the tactic `dne` | Tactic, Core, Algebra, Relation, Types |
| `Principia.All` | `From Principia Require Import All` brings in every layer except Axioms | every layer but Axioms |

**`Axioms` is the only layer that may introduce axioms**, and no other layer depends on it, so everything else stays axiom-free under `Print Assumptions`. Import it explicitly, with `From Principia Require Import Axioms.All`, when a development needs it.

- **One axiom.** `Classical.excluded.middle` states `forall (P : Prop), P \/ ~ P`; the rest is proved from it: `Classical.negation.double.elimination` (`~ ~ A -> A`), `Classical.Peirce` (`((A -> B) -> A) -> A`), `Classical.De.Morgan.conjunction` (`~ (A /\ B) -> ~ A \/ ~ B`) and `Classical.De.Morgan.universal` (`~ (forall x, P x) -> forsome x, ~ P x`), the halves of De Morgan that `Core` leaves out, `Classical.contraposition.converse` (`(~ B -> ~ A) -> A -> B`) and `Classical.conditional.disjunction` (`(A -> B) <-> ~ A \/ B`).
- **Two complete lattices.** `Classical.completeness.bool` and `Classical.completeness.nat0.divisibility` prove `Bool` and divisibility on `Nat0` complete lattices by the excluded middle; they are theorems, not instances, and a proof passes them by name. See [Lattice](lattice.md).
- **The tactic `dne`** applies `Classical.negation.double.elimination`, and exists only where `Axioms` is imported.
- **A proof says whether it is classical.** `Print Assumptions Classical.Peirce` lists `Classical.excluded.middle`; `Print Assumptions Negation.triple.reduction` says `Closed under the global context`.

---

## Beside the layers

Two directories sit beside `theories/` and are not part of the library: an opam installation leaves both out.

| Directory | Holds |
|:---|:---|
| `test/` | The theory `principia_test`: one file per umbrella, each importing that umbrella alone, and `TacticAll.v` and `CoreTacticAll.v` for the tactics |
| `extraction/` | `Extract.v`, which extracts the computing modules of `Types` and `Coding` to OCaml, and `extraction_test.ml`, which runs the result; see [Extraction](extraction.md) |

---

## Groups inside a layer

In `Core`, `Types` and `Coding`, whose `dune` files carry `(include_subdirs qualified)`, a subdirectory groups related modules and **becomes a segment of the module path**: `theories/Core/Deduction/Conjunction.v` is `Principia.Core.Deduction.Conjunction`. Each group has its own umbrella, such as `From Principia Require Import Core.Deduction.All`.

| Group | Holds |
|:---|:---|
| `Core/Deduction/` | The connectives, `Verum`, `Falsum`, `forsome` and the syllogisms |
| `Types/Base/` | The types built from no other type: `Empty`, `Unit`, `Bool`, `Comparison`, `Kleene3` |
| `Types/Collection/` | `List`, `List.Plus`, `List.Heterogeneous` and `List.Fixed`, the tree family in `Tree.v`: `Tree.Binary`, `Tree.Bst`, the search tree over `Tree.Binary`, `Tree.Avl`, the balanced search tree, and `Tree.Heap`, the leftist heap, with `Tree.Heap.Min` and `Tree.Heap.Max`; `Menge.Sorted` in `Menge.v`, a set held in an AVL tree, with `Menge.Predicate`, a set given by the proposition its members satisfy, `Map.Sorted` in `Map.v`, a map held in an AVL tree of pairs, with `Map.Sorted.Annotated`, `Bag.Sorted` in `Bag.v`, a bag held as a sorted map of counts, `Interval` in `Interval.v`, the values between two ends, and `Range` and `Range.Inclusive` in `Range.v`, the values walked by a step function from one end to the other |
| `Types/Derived/` | Operations derived from an algebraic structure: `Power`, an element combined with itself under an operation, and `Support`, whether a value of a semiring differs from `zero` |
| `Types/Former/` | The type formers, which build a type from other types: `Option`, `Product`, `Coproduct`, `Result`, `Assignment`, the dependent `Sigma`, and `Assert`, the proposition a `Bool` reads as |
| `Types/Literal/` | `Literal`, the reader behind `Number Notation` and `String Notation`, and `DEC` and `HEX`, the digit types a number literal is read into, which `Literal` joins over both bases; `Literal.Byte` is the byte a string literal arrives in |
| `Types/Number/` | `Nat` with `Nat.Fast`, `Nat0` with `Nat0.Fast`, `Integer`, `Rational` with `Rational.Fast`; `Types.Number.All` also forwards `Literal` and `Assert` |
| `Types/Number/Binary/` | `Bin.Signed`, also forwarded by `Types.Number.All` |
| `Types/Typeclass/` | The type classes of `Types`: `Ordered` and `Comparable`, which order and tell apart the values of a type, `Container`, `Functor`, `Monad` and `Sized`, which describe a container, and `Iterator` and `Iterable`, which walk one; `Types.Collection.All` also forwards the container classes, `Iterator` and `Iterable`, and `Coding.Structure.All` and `Coding.Text.All` forward `Container`, `Iterable` and `Sized` |
| `Coding/Calendar/` | `Month`, the twelve months, and `Weekday`, the seven days of the week, kept with the calendars rather than in `Types/Base/` |
| `Coding/Calendar/Gregorian/` | `Date`, a date of the proleptic Gregorian calendar, and `IsoWeekDate`, the same day as an ISO 8601 week date |
| `Coding/Machine/` | The fixed-width units a machine stores: `Bit`, `Byte`, `Modular`, `Signed` and `Unsigned`, the laws the integers below share, `Word`, the laws the words below share, and `Endian`, the order a word's bytes take in memory |
| `Coding/Machine/Word/` | The words `Word.W16` to `Word.W128`, and `ARM`, `X86`, `MIPS` and `RISCV`, each architecture's names for them |
| `Coding/Machine/Signed/` | The signed integers `I8` to `I64`, each an instance of `Signed` |
| `Coding/Machine/Unsigned/` | The unsigned integers `U8` to `U64`, each an instance of `Unsigned` |
| `Coding/Serialization/` | The formats a value is written in as text and read back from: `Json` |
| `Coding/Structure/` | The structures a program knows by name: `Tuple`, which is `List.Heterogeneous`, and `Array`, which is `List.Fixed`, each with operations of its own; `Stack`, which is `List` reached at its head; `Queue` and `Queue.DE`, the double-ended queue, each held as two lists; and `Queue.Priority`, which is `Tree.Heap` |
| `Coding/Text/` | The text types: `Ascii` and `Ascii.String`, `Utf8` and `Utf8.String` |
