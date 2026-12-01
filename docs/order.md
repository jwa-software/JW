<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Order

An order is a relation that says which of two values comes first. `Relation/Order/` names four kinds of order as classes, each built from the properties of [Relations](relations.md), and `Types/Typeclass/Ordered.v` holds the class through which the data types get their orders:

| Class | Holds | An example |
|:---|:---|:---|
| `PartialOrder R` | `Reflexive R`, `Antisymmetric R` and `Transitive R` | "divides" on `Nat0` |
| `TotalOrder R` | `PartialOrder R` and `Total R` | `<=` on `Nat0` |
| `StrictPartialOrder R` | `Irreflexive R` and `Transitive R` | `<` on `Nat0` |
| `StrictTotalOrder R` | `StrictPartialOrder R` and `Trichotomous R` | `<` on `Nat0` |
| `Ordered compare lt` | a function `compare` that decides the strict order `lt` | the order of every number, character and string type |

- **An order comes in two forms.** `<=` admits equal values and `<` does not. The first two classes describe the one form, the next two the other.
- **None of the four adds a law.** Each is a name for properties held together, so each gives the fields of those properties: `Transitive.transitivity`, `Total.totality`.
- **`Ordered` is where the orders of the library come from.** One instance of it gives a type its `<`, its `<=`, and all four order classes.

`From JW Require Import Relation.Order.All` brings the four classes, and `Types.Typeclass.Ordered` the fifth. The examples on this page are in `Nat0`, under the key `%n0`.

---

## PartialOrder

- **The problem.** Some values are comparable and some are not. `2` divides `6`, and neither of `2` and `3` divides the other. A proof about such a relation still chains facts and still closes `x = y` from two bounds; it needs a name for exactly that much.
- **The class.** `PartialOrder R` holds `Reflexive R`, `Antisymmetric R` and `Transitive R`.
- **Instances.** `Nat0_divides_partial_order` for `Nat0.Divides`, and `Kleene3_information_partial_order` for the information order of [`Kleene3`](base.md), where `true` and `false` are not comparable. Every `TotalOrder` holds one as well.
- **In a proof.** `Reflexive.reflexivity n` proves `Nat0.Divides n n`, and `Antisymmetric.antisymmetry m n` takes the two divisibilities and proves `m = n`.
- **What it does not say.** That two values compare. `Nat0.Divides` has no `Total` instance, so a proof by the two cases `x` divides `y` or `y` divides `x` is not available.

---

## TotalOrder

- **The problem.** On numbers, any two values compare: `x <= y`, or `y <= x`. Sorting a list and taking the greater of two values both rest on that, beside the three laws of a partial order.
- **The class.** `TotalOrder R` holds `PartialOrder R` and `Total R`.
- **Instances.** One for the `<=` of every type with an `Ordered` instance, `Nat0` and `AsciiStr` among them.
- **In a proof.** The four properties are each found from the one instance: `Reflexive.reflexivity`, `Antisymmetric.antisymmetry`, `Transitive.transitivity` and `Total.totality`.
- **What it does not say.** Which of the two cases holds. That is a computation, and it is `Ordered`'s.

---

## StrictPartialOrder

- **The problem.** "Before" leaves equal values out: nothing is before itself, and "before" still chains. An order stated in this form needs its own two laws, since `<` is not reflexive.
- **The class.** `StrictPartialOrder R` holds `Irreflexive R` and `Transitive R`.
- **Instances.** One for the `<` of every type with an `Ordered` instance.
- **In a proof.** `Irreflexive.irreflexivity` and `Transitive.transitivity`. Together they give more than each alone: where `x < y` holds, `y < x` does not, as the last section of this page proves once for every strict partial order.
- **What it does not say.** That two different values compare; that is `StrictTotalOrder`.

---

## StrictTotalOrder

- **The problem.** Two numbers stand in one of three ways: `x < y`, `x = y`, or `y < x`. A proof by those three cases needs them to cover every pair.
- **The class.** `StrictTotalOrder R` holds `StrictPartialOrder R` and `Trichotomous R`.
- **Instances.** One for the `<` of every type with an `Ordered` instance.
- **In a proof.** `Trichotomous.trichotomy m n` gives the three cases, beside the two fields of the strict partial order.
- **What it does not say.** Which of the three cases holds; that again is `Ordered`'s.

---

## Ordered

- **The problem.** The four classes above are propositions: they state that two values compare, and compute nothing. A program has to decide: `Nat0.compare 3 5` answers `Comparison.Lt`. The answer and the proposition must agree, or a proof about `<` says nothing about what the program does.
- **The class.** `Ordered compare lt` joins a function `compare : A -> A -> Comparison`, which answers `Comparison.Lt`, `Comparison.Eq` or `Comparison.Gt`, to a relation `lt`. It has three fields: `Ordered.transitivity` of `lt`; `Ordered.specification`, `(compare m n = Comparison.Lt <-> lt m n) /\ (compare m n = Comparison.Eq <-> m = n)`; and `Ordered.antisymmetry`, `compare m n = Comparison.transpose (compare n m)`, the answer turned round when the arguments are.
- **What follows from the three fields.** `Ordered.LessOrEqual lt m n` is `m = n \/ lt m n`. `Ordered.eq`, `Ordered.le`, `Ordered.lt`, `Ordered.ge` and `Ordered.gt` answer a `Bool`, and `Ordered.min` and `Ordered.max` pick one of two values. **Every type with an instance names all seven as its own**: `Nat0.eq 5 5`, `Nat0.le 3 5`, `Nat0.lt 3 5`, `Nat0.ge 5 3` and `Nat0.gt 5 3` are `true`, `Nat0.min 3 5` is `3`, and `Nat0.max 3 5` is `5`.
- **The two tests that read from the right are the other two turned round.** `Ordered.order.strict.transposition` states `Ordered.gt compare m n = Ordered.lt compare n m`, and `Ordered.order.transposition` states `Ordered.ge compare m n = Ordered.le compare n m`.
- **Each test reflects its relation, both ways.** The test's answer `true` is the relation, and `false` its opposite:

| Test | Answers `true` exactly when | Answers `false` exactly when |
|:---|:---|:---|
| `Ordered.eq compare m n` | `m = n` (`Ordered.comparison.equality.reflection`) | `~ (m = n)` (`Ordered.comparison.equality.refutation`) |
| `Ordered.le compare m n` | `Ordered.LessOrEqual lt m n` (`Ordered.order.reflection`) | `lt n m` (`Ordered.order.refutation`) |
| `Ordered.lt compare m n` | `lt m n` (`Ordered.order.strict.reflection`) | `Ordered.LessOrEqual lt n m` (`Ordered.order.strict.refutation`) |

- **The strict test is the complement of the other.** `Ordered.order.strict.complement` states `Ordered.lt compare m n = Bool.negate (Ordered.le compare n m)`. In the laws, a bare `lt` is the order relation the instance decides, so the test is written `Ordered.lt`.
- **Instances.** One per ordered type: `Nat_ordered`, `Nat0.Nat0_ordered`, `Integer_ordered`, `Rational_ordered` and those of the binary numbers; `U8.U8_ordered` to `I64.I64_ordered`; `Ascii.Ascii_ordered`, `AsciiStr.AsciiStr_ordered`, `Utf8.Utf8_ordered` and `Utf8Str.Utf8Str_ordered`; `Kleene3.Kleene3_ordered`; `Month.Month_ordered`, `Weekday.Weekday_ordered`, `Date.Date_ordered` and `IsoWeekDate.IsoWeekDate_ordered`. From any of them the instances `Ordered_strict_partial_order`, `Ordered_strict_total_order` and `Ordered_total_order` give the four order classes, so every property of [Relations](relations.md) is found for that type's `<` and `<=`; and `Ordered_min_idempotent` and `Ordered_max_idempotent` make its `min` and `max` `Idempotent`. See [Algebra](algebra.md).
- **In a proof.** A computed answer becomes a proposition through the laws: `Ordered.comparison.strict.specification 3 5` states `Nat0.compare 3 5 = Comparison.Lt <-> 3 < 5`, and the left side holds by computation. `Ordered.order.reflection` does the same for `le` and `<=`, and `Ordered.comparison.equality.reflection` for `eq` and `=`. The laws of `min` and `max` are under `Ordered.minimum` and `Ordered.maximum`: `Ordered.maximum.universality` proves `max m n <= k` from `m <= k` and `n <= k`.
- **Mixing `<` and `<=`.** `Ordered.order.mixed.left.transitivity` gives `l < n` from `l <= m` and `m < n`, and `Ordered.order.mixed.right.transitivity` from `l < m` and `m <= n`; `Ordered.order.strict.weakening` turns `m < n` into `m <= n`, and `Ordered.order.strict.negation` is `~ (m < n) <-> n <= m`. They hold for every instance; the two mixed laws infer their points from the premises.
- **What it does not say.** Anything of an order that is not total. `Nat0.Divides` has no `Ordered` instance: no `compare` could answer for `2` and `3`. And a container gets no instance by itself: `List.compare cmp` compares two lists, and its laws, such as `List.comparison.specification`, take `Ordered cmp lt` as a premise.

---

## Discernible

- **The problem.** Not every type has an order, yet almost every type can say whether two of its values are the same. `Ordered` cannot serve a type with no order, so the test of equality has an interface of its own.
- **The class.** `Discernible test`, in `Types/Typeclass/Discernible.v`, has one field: `Discernible.reflection`, `test a b = true <-> a = b`. A `test` is a function `A -> A -> Bool` that answers `true` exactly for two equal values.
- **The two functions.** `Discernible.equivalent a b` is `true` when the two are equal, and `Discernible.discern a b` is `true` when they differ. Each type names them as its own: `Bool.equivalent true true` is `true`, and `Nat0.discern 3 5` is `true`.
- **The tester is found for you.** Both functions take the tester as a first argument that is left out: it is found through the type's instance. Write it when you want to name it, as `Discernible.equivalent (test := Nat0.eq) m n`.
- **An ordered type is discernible already.** Every `Ordered compare lt` gives `Discernible (Ordered.eq compare)`, so a type with an order has `equivalent` beside its `eq`, and the two always agree.
- **A type with no order supplies its tester.** `Bool`, `Comparison`, `Unit`, `Empty`, `Bit`, `Byte`, `HWord`, `Word`, `DWord`, `QWord`, `Endian`, `SourceByte` and `Json` each have a `test`, the law `test.reflection`, and an instance `discernible`. `Json.test` compares terms: `15e-1` and `150e-2`, or an object's members in two orders, are two values.
- **A numeral literal is compared as it is written.** The nine types of `Numeral`, which a literal is read into before it becomes a number, are discernible too, digit by digit: `Numeral.Decimal.Digits.discern` tells `007` from `7`, while the numbers they are read into are equal.
- **A container asks its elements.** `List.test tester`, `NonEmptyList.test tester`, `Option.test tester`, `Tree.Binary.test tester`, `Tree.Avl.test tester` and `Menge.Sorted.test tester` take the tester of the elements, and `Product.test`, `Coproduct.test` and `Result.test` take a pair of testers, one for each side: `Product.test (Bool.test, Utf8Str.eq)`. Each is discernible when its elements are, so `List.equivalent l m` works on a list of lists of numbers with nothing more written.

| Law | States |
|:---|:---|
| `Discernible.equivalence.reflection` | `equivalent a b = true <-> a = b` |
| `Discernible.equivalence.reflexivity` | `equivalent a a = true` |
| `Discernible.equivalence.refutation` | `equivalent a b = false <-> ~ (a = b)` |
| `Discernible.equivalence.symmetry` | `equivalent a b = equivalent b a` |
| `Discernible.discernment.complement` | `discern a b = Bool.negate (equivalent a b)` |
| `Discernible.discernment.reflection` | `discern a b = true <-> ~ (a = b)` |
| `Discernible.discernment.refutation` | `discern a b = false <-> a = b` |

- **A type nested under a container.** `List.test.local.reflection` and `Product.test.local.reflection` ask the tester to decide equality only for the elements of the one list, or the components of the one pair. An induction over a type that holds a list of itself has exactly that much to give.
- **A sorted set is compared as its tree.** `Menge.Sorted.test` compares the trees inside, so two sets of the same elements in trees of two shapes are two values.

---

## Using an order in a proof

A law stated over an order class is proved once and holds of every order of that kind:

```
From JW Require Import Coding.All.
From JW Require Import Relation.All.

Theorem asymmetry
  : forall {A : Type} {R : A -> A -> Prop} {S : StrictPartialOrder R} (x : A) (y : A),
      R x y -> ~ R y x.
Proof.
  intros A R S x y forward.
  simpl (~ _) in |- *.
  intro backward.
  ex (Irreflexive.irreflexivity &x (Transitive.transitivity &x &y &x &forward &backward))
    quodlibet.
Qed.

Definition asymmetry_of_numbers
  : forall (m : Nat0) (n : Nat0), (m < n -> ~ (n < m))%n0
  := fun (m : Nat0) (n : Nat0) . asymmetry m n.

Definition asymmetry_of_strings
  : forall (s : AsciiStr) (t : AsciiStr), (s < t -> ~ (t < s))%a
  := fun (s : AsciiStr) (t : AsciiStr) . asymmetry s t.
```

`asymmetry` names no type: from `x < y` and `y < x`, transitivity gives `x < x`, which irreflexivity refuses. `asymmetry_of_numbers` and `asymmetry_of_strings` are that proof at `Nat0` and at `AsciiStr`, the strict partial order of each found through its `Ordered` instance. The library states the same fact for an `Ordered` type as `Ordered.order.strict.asymmetry`.
