<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Order

An order is a relation that says which of two values comes first. `Relation/Order.v` names five kinds of order as classes, read under `Order`, the preorder `Order.Pre` among them, each built from the properties of [Relations](relations.md), and `Types/Typeclass/Ordered.v` holds the class through which the data types get their orders:

| Class | Holds | An example |
|:---|:---|:---|
| `Order.Pre R` | `Reflexive R` and `Transitive R` | `Menge.Sorted.Included`, inclusion of sets held as trees |
| `Order.Partial R` | `Order.Pre R` and `Antisymmetric R` | "divides" on `Nat0` |
| `Order.Total R` | `Order.Partial R` and `Total R` | `<=` on `Nat0` |
| `Order.Partial.Strict R` | `Irreflexive R` and `Transitive R` | `<` on `Nat0` |
| `Order.Total.Strict R` | `Order.Partial.Strict R` and `Trichotomous R` | `<` on `Nat0` |
| `Ordered compare lt` | a function `compare` that decides the strict order `lt` | the order of every number, character and string type |

- **An order comes in two forms.** `<=` admits equal values and `<` does not. The first three classes describe the one form, the next two the other.
- **A name is the order and its adjectives.** `Order.Partial` is a partial order, and the strict form sits inside the other: `Order.Partial.Strict` is a strict partial order. Inside `Relation/Order.v` the property `Total` is written `Relation.Total.Total`, since `Total` there is `Order.Total`.
- **None of the five adds a law.** Each is a name for properties held together, so each gives the fields of those properties: `Transitive.transitivity`, `Total.totality`.
- **`Ordered` is where the orders of the library come from.** One instance of it gives a type its `<`, its `<=`, and all five order classes.

`From Principia Require Import Relation.Order` brings the five classes, `Relation.Closure` the five with the reflexive and the transitive closure, and `Types.Typeclass.Ordered` the sixth. The examples on this page are in `Nat0`, under the key `%n0`.

---

## Order.Pre

- **The problem.** Two values can each be below the other and still be two values. `Menge.Sorted.intersection s t` and `Menge.Sorted.intersection t s` hold the same elements, so each is included in the other, but they may be two trees. Inclusion is reflexive and transitive, and not antisymmetric.
- **The class.** `Order.Pre R` holds `Reflexive R` and `Transitive R`, as its fields `Order.Pre.reflexivity` and `Order.Pre.transitivity`.
- **Instances.** None of its own. Every `Order.Partial` holds one, and so does every lattice, whose order is a preorder: the inclusions `Menge.Sorted.Included`, `Bag.Sorted.Included` and `Menge.Predicate.Included` among them. See [Lattice](lattice.md).
- **In a proof.** With an `Order.Pre R` in hand, `Reflexive.reflexivity` and `Transitive.transitivity` are found from it.
- **What it does not say.** That two values each below the other are equal; that is `Order.Partial`. [Lattice](lattice.md) states such a pair as `Lattice.Equivalent`.

---

## Order.Partial

- **The problem.** Some values are comparable and some are not. `2` divides `6`, and neither of `2` and `3` divides the other. A proof about such a relation still chains facts and still closes `x = y` from two bounds; it needs a name for exactly that much.
- **The class.** `Order.Partial R` holds `Order.Pre R` and `Antisymmetric R`, as its fields `Order.Partial.pre` and `Order.Partial.antisymmetry`, so `Reflexive R` and `Transitive R` come through the preorder.
- **Instances.** `Nat0_divides_partial_order` for `Nat0.Divides`, and `Kleene3_information_partial_order` for the information order of [`Kleene3`](base.md), where `true` and `false` are not comparable. Every `Order.Total` holds one as well.
- **In a proof.** `Reflexive.reflexivity n` proves `Nat0.Divides n n`, and `Antisymmetric.antisymmetry m n` takes the two divisibilities and proves `m = n`.
- **What it does not say.** That two values compare. `Nat0.Divides` has no `Total` instance, so a proof by the two cases `x` divides `y` or `y` divides `x` is not available.

---

## Order.Total

- **The problem.** On numbers, any two values compare: `x <= y`, or `y <= x`. Sorting a list and taking the greater of two values both rest on that, beside the three laws of a partial order.
- **The class.** `Order.Total R` holds `Order.Partial R` and `Total R`.
- **Instances.** One for the `<=` of every type with an `Ordered` instance, `Nat0` and `Ascii.String` among them.
- **In a proof.** The four properties are each found from the one instance: `Reflexive.reflexivity`, `Antisymmetric.antisymmetry`, `Transitive.transitivity` and `Total.totality`.
- **What it does not say.** Which of the two cases holds. That is a computation, and it is `Ordered`'s.

---

## Order.Partial.Strict

- **The problem.** "Before" leaves equal values out: nothing is before itself, and "before" still chains. An order stated in this form needs its own two laws, since `<` is not reflexive.
- **The class.** `Order.Partial.Strict R` holds `Irreflexive R` and `Transitive R`.
- **Instances.** One for the `<` of every type with an `Ordered` instance.
- **In a proof.** `Irreflexive.irreflexivity` and `Transitive.transitivity`. Together they give more than each alone: where `x < y` holds, `y < x` does not. That is `Order.Partial.Strict.asymmetry`, proved once for every strict partial order as the last section of this page shows.
- **What it does not say.** That two different values compare; that is `Order.Total.Strict`.

---

## Order.Total.Strict

- **The problem.** Two numbers stand in one of three ways: `x < y`, `x = y`, or `y < x`. A proof by those three cases needs them to cover every pair.
- **The class.** `Order.Total.Strict R` holds `Order.Partial.Strict R` and `Trichotomous R`.
- **Instances.** One for the `<` of every type with an `Ordered` instance.
- **In a proof.** `Trichotomous.trichotomy m n` gives the three cases, beside the two fields of the strict partial order.
- **What it does not say.** Which of the three cases holds; that again is `Ordered`'s.

---

## Closure.Reflexive

- **The problem.** A strict order gives `<`, and a proof keeps needing `<=` beside it: `n <= n` holds where `n < n` does not. Defining `<=` for each order and proving its laws there repeats one argument once per order.
- **The definition.** `Closure.Reflexive R x y`, in `Relation/Closure.v`, is `x = y \/ R x y`: `R` with every value put below itself. From `<` it builds `<=`, and every ordered type defines its `<=` so: `Nat0.LessThanOrEqualTo` is `Closure.Reflexive Nat0.LessThan`, and `Kleene3.TruthLessThanOrEqualTo` is `Closure.Reflexive Kleene3.TruthLessThan`.
- **The laws.** Each asks only for what it uses:

| Law | States | Asks |
|:---|:---|:---|
| `Closure.Reflexive.reflexivity` | `Closure.Reflexive R x x` | nothing |
| `Closure.Reflexive.inclusion` | `R x y -> Closure.Reflexive R x y` | nothing |
| `Closure.Reflexive.transitivity` | `Closure.Reflexive R l m -> Closure.Reflexive R m n -> Closure.Reflexive R l n` | `Transitive R` |
| `Closure.Reflexive.left.absorption` | `Closure.Reflexive R l m -> R m n -> R l n` | `Transitive R` |
| `Closure.Reflexive.right.absorption` | `R l m -> Closure.Reflexive R m n -> R l n` | `Transitive R` |
| `Closure.Reflexive.antisymmetry` | `Closure.Reflexive R m n -> Closure.Reflexive R n m -> m = n` | `Order.Partial.Strict R` |
| `Closure.Reflexive.totality` | `Closure.Reflexive R m n \/ Closure.Reflexive R n m` | `Trichotomous R` |
| `Closure.Reflexive.negation` | `~ R m n <-> Closure.Reflexive R n m` | `Order.Total.Strict R` |

- **Absorption.** In the two absorption laws the closure in one premise leaves no trace in the conclusion: `l <= m` and `m < n` give `l < n`. `left` and `right` name the premise the closure stands in.
- **Instances.** `Closure_Reflexive_partial_order` makes the closure of a strict partial order an `Order.Partial`, and `Closure_Reflexive_total_order` the closure of a strict total order an `Order.Total`. `Antisymmetric.antisymmetry` and `Total.totality` are then found at `Closure.Reflexive R` from the strict order alone.
- **What it does not say.** That `R` is an order. `reflexivity` and `inclusion` hold of every relation, and the other laws hold of every relation with the properties they ask for.

---

## Closure.Transitive

- **The definition.** `Closure.Transitive R x y`, in `Relation/Closure.v`, holds when `y` is reached from `x` in one step of `R` or more. It is an inductive proposition with two constructors: `Closure.Transitive.step` for one step, `R x y`, and `Closure.Transitive.extension` for a step followed by more, `R x y` and `Closure.Transitive R y z`. `Closure.Transitive.induction` is its eliminator.
- **The laws.** `Closure.Transitive.inclusion` states `R x y -> Closure.Transitive R x y`, and `Closure.Transitive.transitivity` joins two chains; `Closure_Transitive_transitive` makes the closure `Transitive` for every `R`.
- **With the reflexive closure.** `Closure.Reflexive (Closure.Transitive R)` takes zero steps or more: `Graph.Directed.Reachable` is this closure of a graph's edges.

---

## Ordered

- **The problem.** The five classes above are propositions: they state that two values compare, and compute nothing. A program has to decide: `Nat0.compare 3 5` answers `Comparison.Less`. The answer and the proposition must agree, or a proof about `<` says nothing about what the program does.
- **The class.** `Ordered compare lt` joins a function `compare : A -> A -> Comparison`, which answers `Comparison.Less`, `Comparison.Equal` or `Comparison.Greater`, to a relation `lt`. It has three fields: `Ordered.transitivity` of `lt`; `Ordered.specification`, `(compare m n = Comparison.Less <-> lt m n) /\ (compare m n = Comparison.Equal <-> m = n)`; and `Ordered.antisymmetry`, `compare m n = Comparison.transpose (compare n m)`, the answer turned round when the arguments are.
- **What follows from the three fields.** The `<=` of `lt` is its reflexive closure, `Closure.Reflexive lt m n`, which is `m = n \/ lt m n`. `Ordered.equal_to`, `Ordered.less_than_or_equal_to`, `Ordered.less_than`, `Ordered.greater_than_or_equal_to` and `Ordered.greater_than` answer a `Bool`, and `Ordered.min` and `Ordered.max` pick one of two values. **Every type with an instance names all seven as its own**: `Nat0.equal_to 5 5`, `Nat0.less_than_or_equal_to 3 5`, `Nat0.less_than 3 5`, `Nat0.greater_than_or_equal_to 5 3` and `Nat0.greater_than 5 3` are `true`, `Nat0.min 3 5` is `3`, and `Nat0.max 3 5` is `5`.
- **The two tests that read from the right are the other two turned round.** `Ordered.order.strict.transposition` states `Ordered.greater_than compare m n = Ordered.less_than compare n m`, and `Ordered.order.transposition` states `Ordered.greater_than_or_equal_to compare m n = Ordered.less_than_or_equal_to compare n m`.
- **Each test reflects its relation, both ways.** The test's answer `true` is the relation, and `false` its opposite:

| Test | Answers `true` exactly when | Answers `false` exactly when |
|:---|:---|:---|
| `Ordered.equal_to compare m n` | `m = n` (`Ordered.comparison.equality.reflection`) | `~ (m = n)` (`Ordered.comparison.equality.refutation`) |
| `Ordered.less_than_or_equal_to compare m n` | `Closure.Reflexive lt m n` (`Ordered.order.reflection`) | `lt n m` (`Ordered.order.refutation`) |
| `Ordered.less_than compare m n` | `lt m n` (`Ordered.order.strict.reflection`) | `Closure.Reflexive lt n m` (`Ordered.order.strict.refutation`) |

- **The strict test is the complement of the other.** `Ordered.order.strict.complement` states `Ordered.less_than compare m n = Bool.negate (Ordered.less_than_or_equal_to compare n m)`. In the laws, a bare `lt` is the order relation the instance decides, so the test is written `Ordered.less_than`.
- **Instances.** One per ordered type: `Nat_ordered`, `Nat0.Nat0_ordered`, `Integer_ordered`, `Rational_ordered` and those of the binary numbers; `U8.U8_ordered` to `I64.I64_ordered`; `Ascii.Ascii_ordered`, `Ascii.String.Ascii_String_ordered`, `Utf8.Utf8_ordered` and `Utf8.String.Utf8_String_ordered`; `Kleene3.Kleene3_ordered`; `Month.Month_ordered`, `Weekday.Weekday_ordered`, `Date.Date_ordered` and `IsoWeekDate.IsoWeekDate_ordered`. Two more order a type built from ordered types, lexicographically: `List.List_ordered` orders `List A` by `List.compare compare` from `Ordered compare lt` on the elements, and `Product.Product_ordered` orders `Product A B` by `Product.compare compareA compareB` from an instance on each component, the first components first and the second only where the first are equal, so a `Map.Sorted` keyed by lists or by pairs finds its instance with nothing more written. From any of them the instances `Ordered.Ordered_strict_partial_order` and `Ordered.Ordered_strict_total_order` give the two strict classes of `<`, and `Closure_Reflexive_partial_order` and `Closure_Reflexive_total_order` the other two of `<=`, so every property of [Relations](relations.md) is found for that type's `<` and `<=`; and `Ordered_min_idempotent` and `Ordered_max_idempotent` make its `min` and `max` `Idempotent`. See [Algebra](algebra.md). `Ordered_min_max_lattice` and `Ordered_min_max_distributive_lattice` make `min` and `max` the meet and the join of a distributive lattice under `<=`. See [Lattice](lattice.md).
- **In a proof.** A computed answer becomes a proposition through the laws: `Ordered.comparison.strict.specification 3 5` states `Nat0.compare 3 5 = Comparison.Less <-> 3 < 5`, and the left side holds by computation. `Ordered.order.reflection` does the same for `less_than_or_equal_to` and `<=`, and `Ordered.comparison.equality.reflection` for `equal_to` and `=`. The laws of `min` and `max` are under `Ordered.minimum` and `Ordered.maximum`: `Ordered.maximum.universality` proves `max m n <= k` from `m <= k` and `n <= k`.
- **Mixing `<` and `<=`.** The laws of `Closure.Reflexive`, in its section above, serve every instance, and `Types.Typeclass.Ordered` re-exports them: `Closure.Reflexive.left.absorption` gives `l < n` from `l <= m` and `m < n`, and `Closure.Reflexive.right.absorption` from `l < m` and `m <= n`; `Closure.Reflexive.inclusion` turns `m < n` into `m <= n`, and `Closure.Reflexive.negation` is `~ (m < n) <-> n <= m`. The two absorption laws infer their points from the premises.
- **What it does not say.** Anything of an order that is not total. `Nat0.Divides` has no `Ordered` instance: no `compare` could answer for `2` and `3`. And a type built from others is ordered only through theirs: `List.List_ordered` and `Product.Product_ordered` take the instance of the elements, and the other containers, such as `Menge.Sorted` and `Map.Sorted`, have none.

---

## Comparable

- **The problem.** Not every type has an order, yet almost every type can say whether two of its values are the same. `Ordered` cannot serve a type with no order, so the test of equality has an interface of its own.
- **The class.** `Comparable A`, in `Types/Typeclass/Comparable.v`, has two fields: `Comparable.equal_to`, a function `A -> A -> Bool`, and `Comparable.reflection`, `equal_to a b = true <-> a = b`, which says that `equal_to` answers `true` exactly for two equal values.
- **One function for every type.** `Comparable.equal_to a b` finds the instance from the type of `a` and `b`: `Comparable.equal_to true true` is `true`, and `Comparable.equal_to 3%n0 5%n0` is `false`. That two values differ is `Bool.negate (Comparable.equal_to a b)`.
- **An ordered type is comparable already.** Every `Ordered compare lt` gives `Comparable A` by the instance `Ordered_comparable`, whose `equal_to` is `Ordered.equal_to compare`, so a type with an order needs no instance of its own.
- **A type with no order supplies its test.** `Bool`, `Comparison`, `Unit`, `Empty`, `Bit`, `Byte`, `Word.W16`, `Word.W32`, `Word.W64`, `Word.W128`, `Endian`, `Literal.Byte` and `Json` each have an `equal_to`, the law `equality.reflection`, and an instance named after the type, such as `Json.Json_comparable`. `Json.equal_to` compares terms: `15e-1` and `150e-2`, or an object's members in two orders, are two values.
- **A numeral literal is compared as it is written.** The nine types of `Literal` (`Literal.DEC.Unsigned` to `Literal.Fractional`), which a literal is read into before it becomes a number, are comparable too, digit by digit: `Comparable.equal_to` tells `007` from `7` as `Literal.DEC.Unsigned`, while the numbers they are read into are equal.
- **A container asks its elements.** `List.equal_to tester`, `List.Plus.equal_to tester`, `Option.equal_to tester`, `Tree.Binary.equal_to tester`, `Tree.Avl.equal_to tester` and `Menge.Sorted.equal_to tester` take the test of the elements, and `Product.equal_to`, `Coproduct.equal_to` and `Result.equal_to` take a pair of tests, one for each side: `Product.equal_to (Bool.equal_to, Utf8.String.equal_to)`. Each is comparable when its elements are: its instance hands `Comparable.equal_to` of the elements to its `equal_to`, and its law `equality.reflection` takes the instance of the elements, so `Comparable.equal_to l m` works on a list of lists of numbers with nothing more written.

| Law | States |
|:---|:---|
| `Comparable.reflection` | `equal_to a b = true <-> a = b` |
| `Comparable.equality.reflexivity` | `equal_to a a = true` |
| `Comparable.equality.refutation` | `equal_to a b = false <-> ~ (a = b)` |
| `Comparable.equality.symmetry` | `equal_to a b = equal b a` |

- **A type nested under a container.** `List.equality.local.reflection` and `Product.equality.local.reflection` ask the tester to decide equality only for the elements of the one list, or the components of the one pair. An induction over a type that holds a list of itself has exactly that much to give.
- **A sorted set is compared as its tree.** `Menge.Sorted.equal_to` compares the trees inside, so two sets of the same elements in trees of two shapes are two values.

---

## Using an order in a proof

A law stated over an order class is proved once and holds of every order of that kind:

```
From Principia Require Import Coding.All.
From Principia Require Import Relation.All.

Theorem asymmetry
  : forall {A : Type} {R : A -> A -> Prop} {S : Order.Partial.Strict R} (x : A) (y : A),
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
  : forall (s : Ascii.String) (t : Ascii.String), (s < t -> ~ (t < s))%a
  := fun (s : Ascii.String) (t : Ascii.String) . asymmetry s t.
```

`asymmetry` names no type: from `x < y` and `y < x`, transitivity gives `x < x`, which irreflexivity refuses. `asymmetry_of_numbers` and `asymmetry_of_strings` are that proof at `Nat0` and at `Ascii.String`, the strict partial order of each found through its `Ordered` instance. The library states the same fact for every strict partial order as `Order.Partial.Strict.asymmetry`.
