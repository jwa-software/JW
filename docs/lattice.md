<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Lattice

A lattice is an order in which any two values have a greatest value below both, their **meet**, and a least value above both, their **join**. `Relation/Lattice.v` states it as a class over a preorder, read under `Lattice`, with three kinds of lattice beside it:

| Class | Holds | Adds the law |
|:---|:---|:---|
| `Lattice le meet join` | `Order.Pre le` | `infimum`, `supremum` |
| `Lattice.Bounded.Below le meet join bottom` | `Lattice le meet join` | `minimum` |
| `Lattice.Bounded.Above le meet join top` | `Lattice le meet join` | `maximum` |
| `Lattice.Bounded le meet join bottom top` | `Lattice.Bounded.Below` and `Lattice.Bounded.Above` | -- |
| `Lattice.Distributive le meet join` | `Lattice le meet join` | `distributivity` |
| `Lattice.Complete le meet join` | `Lattice le meet join` | `infimum`, `supremum`, of every set |

- **The order, the meet and the join are parameters.** A class names them; it does not compute them. So one type can carry two lattices: `Nat0` is a lattice under `<=` with `Nat0.min` and `Nat0.max`, and under `Nat0.Divides` with `Nat0.gcd` and `Nat0.lcm`.
- **A class is a proposition, and its fields are its laws.** A field is read behind the name of its class: `Lattice.infimum`, `Lattice.Bounded.Below.bottom`.
- **A class gives the laws of the classes it holds.** With a `Lattice.Distributive` in hand, every law of `Lattice` is found without being asked for.

`From Principia Require Import Relation.Lattice` brings the six classes and their laws, and `Relation.All` exports it. An instance comes with the file of its type, `Bool_and_or_lattice` with `Bool`. The examples on this page are in `Nat0`, under the key `%n0`, and in `Bool`.

---

## Lattice

- **The problem.** The smaller of two numbers, the conjunction of two booleans, the intersection of two sets and the greatest common divisor of two numbers are one idea: the greatest value below both. Each has the same laws, commutativity, associativity, absorption, and each would otherwise prove them again.
- **The class.** `Lattice le meet join` has three fields:
  - `Lattice.pre`, an `Order.Pre le`: `le` is reflexive and transitive. See [Order](order.md).
  - `Lattice.infimum`: `le c (meet a b) <-> (le c a /\ le c b)`. `meet a b` is below `a` and `b`, and above everything that is below both.
  - `Lattice.supremum`: `le (join a b) c <-> (le a c /\ le b c)`, the same for `join` from above.
- **Why a preorder.** A partial order also asks that two values each below the other be equal. That fails on sets kept as trees: `Menge.Sorted.intersection s t` and `Menge.Sorted.intersection t s` hold the same elements, so each is included in the other, but they may be two trees and so two values. A class over a partial order could not take `Menge.Sorted.Included` at all.
- **Equivalence instead of equality.** `Lattice.Equivalent a b` is `a [= b /\ b [= a`: each below the other. Every law of a lattice that would be an equation is stated with it: `Lattice.meeting.commutativity a b` proves `Lattice.Equivalent (meet a b) (meet b a)`, which holds on every lattice, sets included.
- **Back to an equation.** Where the order is a partial order, `Lattice.equivalence.antisymmetry` turns `Lattice.Equivalent a b` into `a = b`. It asks for an `Order.Partial le`, found by search: on `Nat0`, the `<=` of its `Ordered` instance and `Nat0_divides_partial_order` are both partial orders.

---

## The notations

- **`[=` is the order.** `(a [= b)%lattice` is `Lattice.Below a b`, which is `le a b` of the lattice found for the type of `a`: on `Nat0` it is `a <= b`, and on `Bool` it is `a = true -> b = true`.
- **`[[` is the strict order.** `(a [[ b)%lattice` is `Lattice.StrictlyBelow a b`, which is `a [= b /\ ~ (b [= a)`.
- **The scope is delimited, not opened.** Both live in `principia_lattice_scope`, under the key `%lattice`, so they never take the place of another notation: `[=` under `%k3` is the information order of `Kleene3`, a different relation.
- **`meet` and `join` have no notation.** They are written by name, as the operation of the type: `Nat0.min`, `Bool.and`, `Menge.Sorted.union`.
- **`Equivalent` has no notation either.** It is written `Lattice.Equivalent a b`.

---

## The laws of every lattice

Each law takes the lattice as an instance argument, so it is found from the type:

| Law | States |
|:---|:---|
| `Lattice.meeting.left.intensivity` | `meet a b [= a` |
| `Lattice.meeting.right.intensivity` | `meet a b [= b` |
| `Lattice.meeting.universality` | `c [= a -> c [= b -> c [= meet a b` |
| `Lattice.meeting.commutativity` | `Equivalent (meet a b) (meet b a)` |
| `Lattice.meeting.associativity` | `Equivalent (meet (meet a b) c) (meet a (meet b c))` |
| `Lattice.meeting.idempotence` | `Equivalent (meet a a) a` |
| `Lattice.meeting.monotonicity` | `a [= a' -> b [= b' -> meet a b [= meet a' b'` |
| `Lattice.meeting.absorption` | `Equivalent (meet a (join a b)) a` |
| `Lattice.joining.left.extensivity` | `a [= join a b` |
| `Lattice.joining.right.extensivity` | `b [= join a b` |
| `Lattice.joining.universality` | `a [= c -> b [= c -> join a b [= c` |
| `Lattice.joining.commutativity` | `Equivalent (join a b) (join b a)` |
| `Lattice.joining.associativity` | `Equivalent (join (join a b) c) (join a (join b c))` |
| `Lattice.joining.idempotence` | `Equivalent (join a a) a` |
| `Lattice.joining.monotonicity` | `a [= a' -> b [= b' -> join a b [= join a' b'` |
| `Lattice.joining.absorption` | `Equivalent (join a (meet a b)) a` |
| `Lattice.equivalence.reflexivity`, `.symmetry`, `.transitivity` | `Lattice.Equivalent` is an equivalence |
| `Lattice.equivalence.antisymmetry` | `Equivalent a b -> a = b`, under an `Order.Partial le` |

- **Over a partial order, the laws become classes of [Algebra](algebra.md).** The instances `Lattice_meet_semi_group`, `Lattice_meet_commutative` and `Lattice_meet_idempotent` make `meet` a `Semi.Group`, `Commutative` and `Idempotent`, and the three `Lattice_join_*` instances do the same for `join`.

---

## The instances

| Instance | Type | Order | Meet | Join |
|:---|:---|:---|:---|:---|
| `Ordered_min_max_lattice` | every type with an `Ordered compare lt` | `Closure.Reflexive lt`, its `<=` | `Ordered.min compare` | `Ordered.max compare` |
| `Bool_and_or_lattice` | `Bool` | `Bool.LessThanOrEqualTo`: `a = true -> b = true` | `Bool.and` | `Bool.or` |
| `Menge_Sorted_intersection_union_lattice` | `Menge.Sorted compare` | `Menge.Sorted.Included` | `Menge.Sorted.intersection` | `Menge.Sorted.union` |
| `Bag_Sorted_intersection_supremum_lattice` | `Bag.Sorted compare` | `Bag.Sorted.Included` | `Bag.Sorted.intersection` | `Bag.Sorted.supremum` |
| `Menge_Predicate_intersection_union_lattice` | `Menge.Predicate A` | `Menge.Predicate.Included` | `Menge.Predicate.intersection` | `Menge.Predicate.union` |

- **Every ordered type is a lattice.** `Ordered_min_max_lattice` serves `Nat0`, `Integer`, the strings, the dates and every other type with an `Ordered` instance; on `Kleene3` it is the truth order, `false` below `unknown` below `true`, whose `min` and `max` are `Kleene3.and` and `Kleene3.or` (`Kleene3.conjunction.minimum`, `Kleene3.disjunction.maximum`).
- **A bag's join is not its union.** `Bag.Sorted.union` adds the counts of an element, and `Bag.Sorted.supremum` takes the greater one: an element once in each bag is twice in the union and once in the supremum. The supremum is the join of the inclusion of bags.
- **Divisibility is a theorem, not an instance.** `Nat0.lattice.divisibility` proves `Lattice Nat0.Divides Nat0.gcd Nat0.lcm`. It is never registered, so `[=` on `Nat0` always means `<=`, and a proof names it where it wants it; the next section shows how.

---

## Passing the divisibility lattice

A law of a lattice takes the lattice as an implicit argument named `L`. To use divisibility:

1. **Name the theorem in the law.** `Lattice.meeting.absorption (L := Nat0.lattice.divisibility) a b` proves `Lattice.Equivalent (L := Nat0.lattice.divisibility) (Nat0.gcd a (Nat0.lcm a b)) a`. A statement that leaves `L` out finds the lattice of `<=` instead, so `L` is named wherever divisibility is meant.
2. **Name it again where the equivalence is used.** `Lattice.equivalence.antisymmetry (L := Nat0.lattice.divisibility)` takes that equivalence; its partial order, `Nat0_divides_partial_order`, is found by search.
3. **Read the equation.** The two together prove `Nat0.gcd a (Nat0.lcm a b) = a`.

```
From Principia Require Import Types.All.

Definition absorption_of_divisors
  : forall (a : Nat0) (b : Nat0), Nat0.gcd a (Nat0.lcm a b) = a
  := fun (a : Nat0) (b : Nat0) .
      Lattice.equivalence.antisymmetry (L := Nat0.lattice.divisibility)
        (Nat0.gcd a (Nat0.lcm a b)) a
        (Lattice.meeting.absorption (L := Nat0.lattice.divisibility) a b).

Definition absorption_of_numbers
  : forall (m : Nat0) (n : Nat0), Nat0.min m (Nat0.max m n) = m
  := fun (m : Nat0) (n : Nat0) .
      Lattice.equivalence.antisymmetry (Nat0.min m (Nat0.max m n)) m
        (Lattice.meeting.absorption m n).
```

`absorption_of_numbers` is the same law with nothing named: the lattice of `<=` is found by search. The two theorems of the sections below, `Nat0.lattice.divisibility.bounded` and `Nat0.lattice.divisibility.distributive`, are passed the same way, under the name of their law's argument.

---

## Lattice.Bounded

- **The problem.** Some lattices have a value below every other: `false` among the booleans, `0` among the numbers under `<=`, the empty set among the sets. Some have one above every other: `true`, or `0` under divisibility, since every number divides `0`. A proof about such a value needs its laws: `Bool.and a false` is `false`, and `Bool.or a false` is `a`.
- **The classes.**
  - `Lattice.Bounded.Below le meet join bottom` holds `Lattice le meet join` and adds `Lattice.Bounded.Below.bottom`: `le bottom a` for every `a`.
  - `Lattice.Bounded.Above le meet join top` holds `Lattice le meet join` and adds `Lattice.Bounded.Above.top`: `le a top` for every `a`.
  - `Lattice.Bounded le meet join bottom top` holds both, as its fields `Lattice.Bounded.below` and `Lattice.Bounded.above`, as `Order.Total` holds `Order.Partial`.
- **Laws.** Each stands under the class whose bound it needs. A bound swallows one operation and leaves the other unchanged, as `0` does a product and a sum (`Nat0.multiplication.annihilation`, `Nat0.addition.identity`), and the laws take those names:

| Law | States |
|:---|:---|
| `Lattice.Bounded.Below.meeting.right.annihilation` | `Equivalent (meet a bottom) bottom` |
| `Lattice.Bounded.Below.joining.right.identity` | `Equivalent (join a bottom) a` |
| `Lattice.Bounded.Above.meeting.right.identity` | `Equivalent (meet a top) a` |
| `Lattice.Bounded.Above.joining.right.annihilation` | `Equivalent (join a top) top` |

- **Instances.**
  - `Bool_and_or_bounded_lattice`: `Bool`, from `false` to `true`.
  - `Kleene3_min_max_bounded_lattice`: `Kleene3` in the truth order, from `Kleene3.false` to `Kleene3.true` (`Kleene3.truth.bottom`, `Kleene3.truth.top`).
  - `Nat0_min_max_bounded_below_lattice`: `Nat0` under `<=`, from `0` (`Nat0.order.bottom`).
  - `Menge_Sorted_intersection_union_bounded_below_lattice` and `Bag_Sorted_intersection_supremum_bounded_below_lattice`: from the empty set and the empty bag (`Menge.Sorted.inclusion.bottom`, `Bag.Sorted.inclusion.bottom`).
  - The theorem `Nat0.lattice.divisibility.bounded`: divisibility, from `1` to `0` (`Nat0.divisibility.bottom`, `Nat0.divisibility.top`).
- **In a proof.** `Lattice.Bounded.Below.meeting.right.annihilation a` proves `Lattice.Equivalent (Bool.and a false) false`, the instance found from the type. The divisibility theorem is passed through the field that holds the class of the law: `Lattice.Bounded.Below.meeting.right.annihilation (B := Lattice.Bounded.below (T := Nat0.lattice.divisibility.bounded)) a` proves that `Nat0.gcd a 1` and `1` are equivalent under divisibility, and `Lattice.equivalence.antisymmetry` turns that into `Nat0.gcd a 1 = 1`.
- **What it does not say.** That a bound exists. `Nat0` under `<=` has no greatest number, and the sets and bags have no greatest set, so these three are bounded below only.

---

## Lattice.Distributive

- **The problem.** `Bool.and a (Bool.or b c)` is `Bool.or (Bool.and a b) (Bool.and a c)`, and `Nat0.min a (Nat0.max b c)` is `Nat0.max (Nat0.min a b) (Nat0.min a c)`. Not every lattice has this law, so it is a class of its own.
- **The class.** `Lattice.Distributive le meet join` holds `Lattice le meet join` and adds `Lattice.Distributive.distributivity`: `Lattice.Equivalent (meet a (join b c)) (join (meet a b) (meet a c))`.
- **Laws.**
  - `Lattice.Distributive.meeting.left.distributivity.over.joining` is the field as a law: `meet` distributes over `join`.
  - `Lattice.Distributive.joining.left.distributivity.over.meeting` is the other way: `Lattice.Equivalent (join a (meet b c)) (meet (join a b) (join a c))`. It is proved from the first, so an instance gives one law and gets both.
- **Instances.**
  - `Ordered_min_max_distributive_lattice`: every ordered type, since in a total order `min` distributes over `max`.
  - `Bool_and_or_distributive_lattice`, `Menge_Sorted_intersection_union_distributive_lattice` and `Bag_Sorted_intersection_supremum_distributive_lattice`.
  - The theorem `Nat0.lattice.divisibility.distributive`, from `Nat0.lcm.left.distributivity.gcd`: `Nat0.gcd a (Nat0.lcm b c) = Nat0.lcm (Nat0.gcd a b) (Nat0.gcd a c)`. It is passed as `(D := Nat0.lattice.divisibility.distributive)`.
- **In a proof.** `Lattice.equivalence.antisymmetry` and `Lattice.Distributive.meeting.left.distributivity.over.joining m n k` together prove the equation for `Nat0.min` and `Nat0.max` above; on sets, where there is no partial order, the law stays an equivalence: each side is included in the other.
- **What it does not say.** That the lattice is bounded. `Nat0` under `<=` is distributive and has no greatest number: the two kinds are independent, and a lattice may be either, both or neither.

---

## Sets given by a predicate

- **The problem.** `Menge.Sorted` keeps its elements in a tree, so it is finite and asks of a value whether it is a member. The even numbers, or the numbers a rule reaches, fit in no tree: such a set is known only by the proposition its members satisfy.
- **The type.** `Menge.Predicate A`, in `Types/Collection/Menge.v` beside `Menge.Sorted`, is `A -> Prop`. It is a definition that unfolds, so a predicate is a set as it stands: `fun (n : Nat0) . n = 0%n0` is the set that holds `0`.
  - `Menge.Predicate.Contains a s`: `a` is in `s`, which is `s a`.
  - `Menge.Predicate.Included s t`: every member of `s` is in `t`.
  - `Menge.Predicate.intersection s t` and `Menge.Predicate.union s t`: the elements in both, and in either.
- **Laws.** `Menge.Predicate.intersection.membership` and `Menge.Predicate.union.membership` state what the two operations hold. `Menge.Predicate.intersection.infimum`, `Menge.Predicate.union.supremum`, `Menge.Predicate.inclusion.reflexivity` and `Menge.Predicate.inclusion.transitivity` make the lattice.
- **The instance.** `Menge_Predicate_intersection_union_lattice` is `Lattice Menge.Predicate.Included Menge.Predicate.intersection Menge.Predicate.union`.
- **Equivalent, not equal.** `Menge.Predicate.intersection s t` and `Menge.Predicate.intersection t s` have the same members, so each is included in the other and they are `Lattice.Equivalent`. They are two functions, and the library proves no two functions equal from their values, so the order is a preorder, as it is for `Menge.Sorted`.

---

## Lattice.Complete

- **The problem.** A lattice gives the meet and the join of two values, and so of any finite set. Some arguments need them for every set, infinite ones included: the least fixed point of the next section is the meet of an infinite set.
- **A bound of a set.** `Relation` sits below `Types`, so `Relation/Lattice.v` writes a set as `A -> Prop`, which is what `Menge.Predicate A` unfolds to.
  - `Lattice.Infimum S m`: for every `c`, `c [= m <-> (forall a, S a -> c [= a)`. `m` is a greatest lower bound of `S`, as `Lattice.infimum` says of `meet a b` for the set of `a` and `b`.
  - `Lattice.Supremum S m`: for every `c`, `m [= c <-> (forall a, S a -> a [= c)`, a least upper bound.
  - Under a preorder, two infima of one set are equivalent but may be two values, hence "a" bound and not "the" bound.
- **The class.** `Lattice.Complete le meet join` holds `Lattice le meet join`, as its field `Lattice.Complete.lattice`, and adds two fields:
  - `Lattice.Complete.infimum`: `forall S, forsome m, Lattice.Infimum S m`.
  - `Lattice.Complete.supremum`: `forall S, forsome m, Lattice.Supremum S m`.
- **Existence, not an operation.** The class says that the bounds exist; nothing computes them, since a set given by a predicate cannot be searched. A proof takes one out of the `forsome` and works with what `Lattice.Infimum` says of it.
- **The instance.** `Menge_Predicate_intersection_union_complete_lattice`: the infimum of a set of sets holds the elements in every member, and the supremum the elements in some member. Both are constructive.
- **Complete only classically.** The infimum of a set of booleans is `false` exactly when `false` is in the set, and no constructive proof can ask that of an arbitrary set; divisibility on `Nat0` needs the least number of a set in the same way. Both are complete lattices by the excluded middle, so they are theorems of the `Axioms` layer, in `Axioms/Classical.v`, and never instances:
  - `Classical.completeness.bool`: `Lattice.Complete Bool.LessThanOrEqualTo Bool.and Bool.or`.
  - `Classical.completeness.nat0.divisibility`: `Lattice.Complete Nat0.Divides Nat0.gcd Nat0.lcm`.
  - They exist only where `Principia.Axioms` is imported, and a proof passes them by name, as it passes `Nat0.lattice.divisibility`: `Lattice.Complete.infimum (T := Classical.completeness.bool)`, `Lattice.Complete.Knaster.Tarski.minimum (C := Classical.completeness.nat0.divisibility)`.
- **What it does not say.** That the lattice is bounded or distributive: `Lattice.Complete` holds neither class. The supremum of the empty set is below every value, so a complete lattice has a least value, but only inside a `forsome`.

---

## The Knaster-Tarski theorem

- **The problem.** A set defined by a rule, such as "`0` is in it, and so is the successor of each member", is the smallest set that the rule adds nothing to: the least fixed point of the map that applies the rule once. The Knaster-Tarski fixed-point theorem says that such a point exists whenever the map keeps the order.
- **The definitions.** Both are read through the lattice found for the type, as `[=` is.
  - `Lattice.Monotone f`: `a [= b -> f a [= f b` for every `a` and `b`.
  - `Lattice.Fixed f x`: `Lattice.Equivalent (f x) x`. Under a preorder a fixed point is one up to equivalence.
- **The theorems.** Each takes a monotone `f` on a complete lattice, its class argument named `C`:
  - `Lattice.Complete.Knaster.Tarski.minimum`: `forsome x, Lattice.Fixed f x /\ (forall y, Lattice.Fixed f y -> x [= y)`, a least fixed point. It is an infimum of the values `a` with `f a [= a`.
  - `Lattice.Complete.Knaster.Tarski.maximum`: `forsome x, Lattice.Fixed f x /\ (forall y, Lattice.Fixed f y -> y [= x)`, a greatest fixed point, a supremum of the values `a` with `a [= f a`.
- **Constructive.** The proofs use the order and the bound the class gives, nothing more, so on `Menge.Predicate` the least fixed point comes without an axiom.
- **In a proof.** The rule above, on sets of `Nat0`:

```
From Principia Require Import Relation.Lattice.
From Principia Require Import Types.Collection.All.

Definition rule
  : Menge.Predicate Nat0 -> Menge.Predicate Nat0
  := fun (s : Menge.Predicate Nat0) .
      Menge.Predicate.union
        (fun (n : Nat0) . n = 0%n0)
        (fun (n : Nat0) . forsome (m : Nat0), Menge.Predicate.Contains m s /\ n = (++ m)%n0).
```

1. **Prove `Lattice.Monotone rule`.** If `s` is included in `t`, a successor of a member of `s` is a successor of a member of `t`.
2. **Apply the theorem.** `Lattice.Complete.Knaster.Tarski.minimum rule` takes that proof and gives an `x` with `Lattice.Fixed rule x`, least among the fixed points; the complete lattice of `Menge.Predicate Nat0` is found by search.
3. **Use the fixed point.** `Lattice.Fixed rule x` holds `rule x [= x`: `0` is in `x`, and so is the successor of each member. Induction on the number then shows that `x` holds every number, and the infimum is never computed.
