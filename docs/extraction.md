<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Extraction

A definition proved correct in Rocq can be run outside it. Rocq's extraction turns the definitions into OCaml source, erases every proof, and leaves code that computes what the definitions compute. `extraction/` does this for the library and checks the result on every build.

- **The plugin comes with Rocq.** `From Corelib Require Extraction` loads it; `Corelib` ships with Rocq apart from its standard library, so the library keeps its `-noinit` builds.
- **The library itself is unchanged.** `extraction/` is outside `theories/`, and no theory imports it.
- **The output is generated, never committed.** `make build` writes it under `_build/default/extraction/`, as it writes the `.vo` files.

---

## What is extracted

`extraction/Extract.v` extracts every module of `Types` and `Coding` that computes, and `Tropical` of `Algebra`, into one OCaml module, `Principia`, in `Principia.ml` and `Principia.mli`:

- the tropical semiring `Tropical.Semi.Ring`, with its `add` and `mul`;

- the base types `Bool`, `Comparison`, `Empty`, `Unit` and `Kleene3`, with `Comparable`, `Coproduct`, `Option`, `Ordered`, `Power`, `Product`, `Result`, `Sigma` and `Support`;
- the calendar types `Month`, `Weekday`, `Date` and `IsoWeekDate`, the proofs a `Date` and an `IsoWeekDate` carry erased;
- the numbers `Nat`, `Nat0`, `Integer`, `Rational`, the literal types of `Literal` with `Literal.Byte`, `Nat.Fast`, `Nat0.Fast` and `Bin.Signed`;
- the machine units `Bit`, `Byte`, `Endian`, `Word.W16` to `Word.W128`, `U8` to `U64` and `I8` to `I64`;
- the collections `List`, `List.Plus`, `Tree` with `Tree.Binary`, `Tree.Bst` and `Tree.Avl`, `Menge` with `Menge.Sorted`, and `Map` with `Map.Sorted` and `Map.Sorted.Annotated`;
- the text types `Ascii`, `Ascii.String`, `Utf8` and `Utf8.String`;
- `Json`, the values of JSON and their text, with `Json.Error`, the reasons a text is refused, and `Json.Selector`, the steps of a path.

`Assert` is a proposition and erases entirely; `Literal` only serves the parsing of literals; `Container`, `Functor`, `Monad` and `Sized` are classes with no computation of their own.

---

## What the output looks like

- **Each type keeps its module.** `Menge.Sorted.insert` is `Principia.Menge.Sorted.insert`, `Kleene3.and` is `Principia.Kleene3.coq_and`, and a type `T` is `coq_T`: the extractor escapes names that OCaml reserves or that would clash, with the prefix `coq_` or `Coq_`.
- **A lowercase module takes `Coq_` too.** OCaml modules are capitalized, so `U8.convert.into.nat0.fast` is `Principia.U8.Coq_convert.Coq_into.Coq_nat0.fast`, and `Json.convert.from.utf8.string.fast` is `Principia.Json.Coq_convert.Coq_from.Coq_utf8.Coq_string.fast`.
- **Proofs disappear.** `Menge.Sorted.T` holds a tree and a proof that the tree is valid; in OCaml it is the tree alone, `'a Tree.Avl.coq_T`, and `Menge.Sorted.insert` is `Tree.Avl.insert`. `Map.Sorted.T` is likewise the tree of pairs alone, `('k * 'v) Tree.Avl.coq_T`.
- **An instance argument that is a proof disappears with it.** `Menge.Sorted.insert` takes `compare`, the element and the set; the `Ordered` instance is gone.
- **A `Sigma` keeps a place for its evidence.** `Sigma A B` takes evidence of any type, so `Sigma.T` extracts with two fields, and where the evidence is a proof the second holds `__`, the value the extractor puts for an erased one. `Json.descend.step.value` answers a `(..., __) Sigma.coq_T`; `Json.descend.value`, which takes its witness, answers a plain `result`.
- **A descent becomes plain recursion.** `Accessible.recursion` extracts to `let rec recursion step x = step x (fun y _ -> recursion step y)`, the proof of accessibility gone and the proof that `y` is below `x` passed as an unused `_`, so `Json.convert.from.utf8.string` runs on its text alone, with no fuel to count down.
- **A case a proof ruled out becomes `assert false`.** `Nat0.divide.nat.exact` divides by a number proved nonzero, and its zero branch, which cannot run, extracts to `assert false`.
- **Five types are OCaml's own, the rest the library's.** `Bool`, `Option`, `Product`, `Result` and `List` extract to `bool`, `option`, pairs, `result` and `list`, so `Menge.Sorted.test.member` answers a `bool`, `Menge.Sorted.convert.into.list` a `list`, and `Result.convert.from.option` a value `Stdlib.Result` works on. Every other type keeps its own: `Kleene3` is `Principia.Kleene3.coq_T`, with `Coq_true`, `Coq_unknown` and `Coq_false`.
- **`Nat`, `Nat0`, `Integer` and `Rational` are unary; `Nat.Fast`, `Nat0.Fast` and `Bin.Signed` are binary.** The unary types are written for proofs: `Nat` is `One` or `Successor n`, so `1000` is a chain of a thousand constructors and arithmetic on large values is slow. `Nat.Fast`, `Nat0.Fast` and `Bin.Signed` are written to compute: `Nat.Fast` is `One`, `b0 n` or `b1 n`, so `1000` takes ten constructors. Code that needs speed computes on the `Bin.Signed` family, linked to the unary types by their conversion laws.

---

## The five mappings

`Extract.v` declares, with Rocq's `Extract Inductive`, which OCaml type each of the five becomes:

| Type | OCaml type | Constructors, in the order the `Inductive` declares them |
|:---|:---|:---|
| `Bool` | `bool` | `true`, `false` |
| `Option` | `option` | `None`, `Some` |
| `Product` | `( * )`, a pair | `(,)` |
| `Result` | `result` | `Ok`, `Error` |
| `List` | `list` | `[]`, `(::)` |

- **Each mapping is trusted.** The extractor pairs the constructors with the OCaml ones by position and checks nothing more, so a mapping is correct only if that order is. `Option` declares `None` first, the reverse of how OCaml usually writes it, and its mapping follows the declaration. `Result A E` takes the value type first and the error type second, as OCaml's `('a, 'e) result` does.
- **A wrong order shows in one of two ways.** For `Option`, `Product` and `List` the constructors take different numbers of arguments, so a swap fails to compile: `The constructor Some expects 1 argument(s)`. For `Bool` both constructors take none, a swap compiles and turns `true` into `false` everywhere, and the test catches it: `Menge.Sorted.test.member` then reports a present element as absent. For `Result` a swap compiles wherever the value and the error share a type, and the test catches it: `Result.convert.from.option true None` then answers `Ok true`.
- **The numbers are not mapped.** OCaml's integers, or Zarith's, would make the arithmetic fast, but each is a mapping of a recursive type onto a primitive one and far more to trust than the five above.

---

## The test

`extraction/extraction_test.ml` runs the extracted code on known values and fails on a wrong one: it builds a `Menge.Sorted` from `1`, `3` and `2` and checks its elements, membership of a present and an absent element, removal and size, builds one from a list that holds `3` twice and checks its elements and a fold, builds a `Map.Sorted` that inserts the key `2` twice and checks its pairs, the value `find` gives for a present and an absent key, `test.member`, removal and size, its keys, values and a fold over them, and `find`, the keys, the values and the size after a `map`, annotates three keys with counts through `Map.Sorted.Annotated` and checks an annotation held and one not held, a `pushforward` along the parity of the key and its `sum`, and a `convolution` along the sum of the keys and its `sum`, adds `0` at a fourth key and checks that `normalize` drops it and that `test.coincident` holds of the two maps and not of the counts and their pushforward, checks that `U8.add` wraps `200 + 100` to `44`, checks `divides`, `test.even`, `test.odd` and `coprime` of `Nat0` and of `Integer` on known numbers, negative ones included, lists the primes below 20 and the composites below 10 through `Nat0.test.prime` and `Nat0.test.composite`, lists the Fibonacci numbers `0` to `10` through `Nat0.fibonacci`, checks two cases of `Kleene3`, checks each of the five mappings through an operation of its type (`Bool.and`, `Option.unwrap.or`, `Product.first` and `Product.second`, `Result.convert.from.option` with the value and the error of one type, `List.concat`), checks `Option.bind`, `List.bind`, `Option.test.some`, `Option.test.none` and `List.convert.from.option`, checks that `Stdlib.Result.is_ok` takes a `Result`, checks `Result.map`, `Result.map.error`, `Result.bind`, `Result.convert.into.option`, `Result.unwrap.or` and `Result.equal_to` through `Comparable.equal_to`, and checks the calendar: four leap years, five day numbers from 0001-01-01 to 9999-12-31, the days before 2001, three dates that `Date.make` refuses, six dates that `Date.convert.from.days` builds from their day numbers, three answers of `Date.convert.from.ordinal` including a `None`, four weekdays, one step each of `Date.add.days`, `Date.add.months` and `Date.add.years`, one `Date.between.days`, three Unix days, two answers of `Date.convert.from.unix.day` including a `None`, three ISO week dates from `IsoWeekDate.convert.from.date`, two dates taken there and back through `IsoWeekDate.convert.into.date`, and four lengths of `IsoWeekDate.weeks.in'.year`, writes three JSON values as text through `Json.convert.into.utf8.string` and compares two through `Comparable.equal_to`, looks members up by name in an object read from text that names one member twice, through `Json.member` and through the map `Map.Sorted.convert.from.list` makes of its members, selects a part of a value through `Json.select` and finds none on a path that does not fit, and reads JSON text through `Json.convert.from.utf8.string` and `Json.convert.from.utf8.string.fast` alike, each passing the same checks: the sample text with and without whitespace, the text the generator writes, a surrogate pair, 1000 numbers and 50 nested arrays, and seven texts it refuses, each with its `Json.Error` and position. OCaml integers go in and come out through conversions to and from the unary numbers, and to and from `Nat.Fast`, `Nat0.Fast` and `Bin.Signed` for `U8`, the calendar and `Json`; OCaml strings through their bytes, to and from `Utf8.String`. `Comparable` has one field the extraction keeps, so its instance is the test itself, and the OCaml code calls `Comparable.equal_to` with the type's `equal_to`.

- **`make build`** extracts the code and compiles it, the library `principia_extraction` and the test with it.
- **`make test`** runs the test. CI runs it after the build.

---

## What is not there yet

- **No number is mapped to an OCaml integer**, for the reason above: the unary types stay unary, and `Nat.Fast`, `Nat0.Fast` and `Bin.Signed` compute in their own binary form.
- **The OCaml library is not installed.** `principia_extraction` has no public name, so an opam installation of `Principia` leaves it out; only code inside the repository can use it.
