<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Result

`Types/Former/Result.v` holds `Result A E`, the outcome of a computation that may fail: a value of `A`, or an error of `E` that says why there is none.

---

## The type

| Constructor | Holds | Example |
|:---|:---|:---|
| `Result.Ok a` | the value, an `A` | `Result.Ok true` |
| `Result.Error e` | the error, an `E` | `Result.Error Nat0.Zero` |

- **The value type comes first.** `Result A E` puts the type of the value before the type of the error, as OCaml's `('a, 'e) result` does, so the type extracts to OCaml's own.
- **A type of its own.** `Coproduct E A` holds the same values, but `Ok` and `Error` say which side is the answer, and `map` acts on the value alone.

---

## Operations

- **`Result.map f r`** applies `f` to the value and leaves an error as it is: `Result.map Bool.negate (Result.Ok true)` is `Result.Ok false`.
- **`Result.map.error g r`** applies `g` to the error and leaves a value as it is.
- **`Result.bind r f`** hands the value on to `f`, which may fail in turn; an error stays as it is, so a chain of `bind` stops at its first error.
- **`Result.unwrap.or d r`** is the value, or `d` when there is an error.
- **`Result.test.ok r` and `Result.test.error r`** tell the two constructors apart.
- **`Result.convert.into.option r`** is `Some` of the value, or `None` for an error, which is dropped; **`Result.convert.from.option e o`** is `Ok` of the value `o` holds, or `Error e` when it holds none.

---

## Laws

- **The constructors.** `Result.distinctness` states `~ (Ok a = Error e)`; `Result.ok.injectivity` and `Result.error.injectivity` state that each constructor is injective.
- **Mapping.** `Result.mapping.identity` and `Result.mapping.composition`, and the same two for `map.error` under `Result.mapping.error`. With them, `Result_functor` makes `fun A . Result A E` a `Functor` for every `E`.
- **Binding.** `Result.binding.left.identity` (`bind (Ok a) f = f a`), `Result.binding.right.identity` (`bind r Ok = r`) and `Result.binding.associativity` (`bind (bind r f) g = bind r (fun a . bind (f a) g)`). With them, `Result_monad` makes `fun A . Result A E` a `Monad` for every `E` (see [Collections](collections.md)).
- **Unwrapping.** `Result.unwrapping.or.retraction` (`unwrap.or d (Ok a) = a`) and `Result.unwrapping.or.fallback` (`unwrap.or d (Error e) = d`).
- **Classification.** `Result.classification.ok.specification` states `test.ok r = true <-> forsome a, r = Ok a`, and `Result.classification.error.specification` the same for `test.error`.
- **Conversion.** `Result.conversion.option.retraction` states `convert.into.option (convert.from.option e o) = o`, and `Result.conversion.option.specification` states `convert.into.option r = Some a <-> r = Ok a`. The other direction does not hold: `convert.from.option e (convert.into.option r)` replaces the error of `r` with `e`.

---

## Equality

`Result.equal_to` takes a pair of testers, one for the values and one for the errors, as `Product.equal_to` and `Coproduct.equal_to` do: `Result.equal_to (Bool.equal_to, Nat0.equal_to)`. `Result.equality.reflection` makes it decide equality when both tests come from `Comparable` instances, and the instance `Result.Result_comparable` makes `Comparable.equal_to` work on results (see [Order](order.md)).
