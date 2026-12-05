<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Base types

A base type is built from no other type: every constructor takes no argument, so its values can be listed. `Types/Base/` holds five:

| Type | Values | What it is for |
|:---|:---|:---|
| `Empty` | none | A type that cannot have an element, the unit of `Coproduct` |
| `Unit` | `Unit.introduction` | A type with nothing to say, the unit of `Product` |
| `Bool` | `true`, `false` | A truth value that a function computes |
| `Comparison` | `Comparison.Less`, `Comparison.Equal`, `Comparison.Greater` | The answer of a three-way comparison |
| `Kleene3` | `Kleene3.true`, `Kleene3.unknown`, `Kleene3.false` | A truth value that may not be known yet |

- **Each type lives in a module of its name.** The carrier is `Bool.T`, written `Bool` on both sides of the module, and the constructors stand behind the namespace: `Comparison.Less`, `Kleene3.unknown`.
- **Only `Bool` hands its constructors back bare.** `true` and `false` are `Bool.true` and `Bool.false`. Every other constructor is written with its type's prefix, so a bare `true` is the `Bool` one beside `Kleene3.true`.
- **The notations are in a scope of their own.** `Bool` has `principia_bool_scope` under the key `%bool`, and `Kleene3` has `principia_kleene3_scope` under `%k3`. Neither is opened: write `(b1 && b2)%bool`, or open the scope.

`From Principia Require Import Types.Base.All` brings the five types and their notations. The laws are written with the type's prefix: `Bool.conjunction.commutativity`.

---

## Empty

- **The problem.** A function sometimes has a case that cannot happen, and its type has to say so. A proposition has `Falsum` for this, and a type needs the same thing.
- **The type.** `Empty` has no constructor, so no value of it can be written. It is to types what `Falsum` is to propositions.
- **From nothing, anything.** `Empty.elimination A e` is a value of any type `A`, from an `e : Empty`. The `match` on `e` has no branch to write.
- **Induction.** `Empty.induction P e` proves `P e` for every `e`, with no case to prove.

---

## Unit

- **The problem.** Some results carry no information, such as an operation that only succeeds or a `Product` with nothing on one side. The type of such a result needs exactly one value.
- **The type.** `Unit` has the one value `Unit.introduction`. It is to types what `Verum` is to propositions.
- **Every value is the one value.** `Unit.surjectivity` states `forall (u : Unit), u = Unit.introduction`. Rocq does not compute this for an inductive type, so it is a law.

---

## Bool

- **The problem.** A proposition cannot be computed: `n = 3` is a statement, not an answer. A test that a program runs needs a value that it can return and that a `match` can take apart.
- **The type.** `Bool` has `true` and `false`. `Assert` (in `Types.Former.Assert`) reads a `Bool` as a proposition, for the laws that tie a test to its statement.
- **The operations.** `Bool.negate`, `Bool.and`, `Bool.or` and `Bool.xor`, written `!`, `&&`, `||` and `^^` under `%bool`. `!` binds tightest, then `&&`, `^^` and `||`: `(! true || false && true)%bool` is `false`.
- **The laws.** `Bool.negation.involution` and De Morgan both ways, under `Bool.negation.De.Morgan`. For each of `conjunction`, `disjunction` and `sejunction`: `associativity`, `commutativity` and `identity`; for `conjunction` and `disjunction`, `idempotence`: `(b && b)%bool = b`. `Bool.conjunction.distributivity.over.sejunction` and `Bool.conjunction.distributivity.over.disjunction`, each with its `left` and `right` halves; `Bool.conjunction.annihilation`: `(false && b)%bool = false`, on both sides; `Bool.disjunction.conicality`: `(b1 || b2)%bool = false` only when both are `false`; `Bool.conjunction.integrality`: `(b1 && b2)%bool = false` only when one is `false`; and `Bool.sejunction.irreflexivity`: `(b ^^ b)%bool = false`.
- **The order.** `Bool.LessThanOrEqualTo a b` is `a = true -> b = true`: `false` is below `true`, and each value below itself.
- **Instances.** `Bool_and_monoid`, `Bool_or_monoid` and `Bool_xor_monoid`, each operation `Commutative`, and `&&` and `||` `Idempotent`. Two semirings, which share `&&` as their product: `Bool_ring`, with `^^` as its sum, and `Bool_or_and_semiring`, with `||`. See [Algebra](algebra.md). Under `Bool.LessThanOrEqualTo`, `&&` is the meet and `||` the join of a lattice from `false` to `true`: `Bool_and_or_lattice`, `Bool_and_or_bounded_lattice` and `Bool_and_or_distributive_lattice`. See [Lattice](lattice.md).

---

## Comparison

- **The problem.** Two `Bool` tests, `<` and `=`, take two runs to order two values, and a search tree or a sort needs all three answers at once.
- **The type.** `Comparison` has `Comparison.Less`, `Comparison.Equal` and `Comparison.Greater`, read as "the first argument is less than, equal to, or greater than the second". Every `compare` of the library returns one, as [Order](order.md) explains.
- **`transpose` swaps the arguments.** `Comparison.transpose Comparison.Less` is `Comparison.Greater`, and `Comparison.Equal` stays. `Comparison.transposition.involution` states that two swaps give the first answer back.
- **Induction.** `Comparison.induction P lt eq gt` proves `P c` for every `c` from the three cases.

---

## Kleene3

- **The problem.** A `Bool` must be `true` or `false`. A value that is not known yet has no `Bool` to hold it: the answer of a computation that has not ended, or an SQL field that is `NULL`. A third value is needed, and the connectives must still give an answer when the known arguments decide it.
- **The type.** `Kleene3` has `Kleene3.true`, `Kleene3.unknown` and `Kleene3.false`, in the truth order from the greatest to the least. This is the strong three-valued logic of Kleene, also called K3.
- **The operations.** `Kleene3.negate`, `Kleene3.and` and `Kleene3.or`, written `!`, `&&` and `||` under `%k3`. `!` swaps `true` and `false` and keeps `unknown`. `&&` takes the lesser of its arguments, and `||` the greater:

| `&&` | `true` | `unknown` | `false` |
|:---|:---|:---|:---|
| **`true`** | `true` | `unknown` | `false` |
| **`unknown`** | `unknown` | `unknown` | `false` |
| **`false`** | `false` | `false` | `false` |

| `\|\|` | `true` | `unknown` | `false` |
|:---|:---|:---|:---|
| **`true`** | `true` | `true` | `true` |
| **`unknown`** | `true` | `unknown` | `unknown` |
| **`false`** | `true` | `unknown` | `false` |

- **A known argument can decide.** `(Kleene3.unknown && Kleene3.false)%k3` is `Kleene3.false`, and `(Kleene3.unknown || Kleene3.true)%k3` is `Kleene3.true`, whatever the unknown value turns out to be.
- **The laws.** `Kleene3.negation.involution` and De Morgan both ways, under `Kleene3.negation.De.Morgan`. For each of `conjunction` and `disjunction`: `associativity`, `commutativity`, `identity`, `idempotence`, `absorption`, and the distributivity over the other, as `Kleene3.conjunction.distributivity.over.disjunction`.
- **Reading an equation back.** Each law below is an `<->`, so it serves both ways, and passes between a formula's value and the values of its parts without a case analysis at the use:

| Law | States |
|:---|:---|
| `Kleene3.conjunction.truth.specification` | `(v1 && v2)%k3 = Kleene3.true` exactly when both are `Kleene3.true` |
| `Kleene3.conjunction.falsity.specification` | `(v1 && v2)%k3 = Kleene3.false` exactly when one is `Kleene3.false` |
| `Kleene3.disjunction.truth.specification` | `(v1 \|\| v2)%k3 = Kleene3.true` exactly when one is `Kleene3.true` |
| `Kleene3.disjunction.falsity.specification` | `(v1 \|\| v2)%k3 = Kleene3.false` exactly when both are `Kleene3.false` |
| `Kleene3.negation.truth.specification` | `(! v)%k3 = Kleene3.true` exactly when `v = Kleene3.false` |
| `Kleene3.negation.falsity.specification` | `(! v)%k3 = Kleene3.false` exactly when `v = Kleene3.true` |
| `Kleene3.negation.unknown.specification` | `(! v)%k3 = Kleene3.unknown` exactly when `v = Kleene3.unknown` |
| `Kleene3.conversion.truth.specification` | `Kleene3.convert.from.bool b = Kleene3.true` exactly when `b = true` |
| `Kleene3.conversion.falsity.specification` | `Kleene3.convert.from.bool b = Kleene3.false` exactly when `b = false` |

- **What it does not have.** The excluded middle and the law of contradiction: `(Kleene3.unknown || ! Kleene3.unknown)%k3` and `(Kleene3.unknown && ! Kleene3.unknown)%k3` are both `Kleene3.unknown`. A law that holds for `Bool` holds for `Kleene3` only when it has no such case.
- **Implication.** `Kleene3.implies v1 v2` is `(! v1 || v2)%k3`, so `Kleene3.implies Kleene3.unknown Kleene3.unknown` is `Kleene3.unknown`, not `Kleene3.true`. `Kleene3.implication.contraposition` states `implies v1 v2 = implies (! v2) (! v1)`.
- **From `Bool`.** `Kleene3.convert.from.bool` sends `true` to `Kleene3.true` and `false` to `Kleene3.false`. The laws under `Kleene3.conversion` state that it is injective (`injectivity`), that it never gives `Kleene3.unknown` (`exclusion`), and that it commutes with `negation`, `conjunction`, `disjunction` and `implication`: `Kleene3.convert.from.bool (Bool.and b1 b2) = (Kleene3.convert.from.bool b1 && Kleene3.convert.from.bool b2)%k3`.
- **Back to `Bool`.** Three values do not fit into two, so there are three ways back, and each says what happens to `Kleene3.unknown`:

| Function | `Kleene3.true` | `Kleene3.unknown` | `Kleene3.false` |
|:---|:---|:---|:---|
| `Kleene3.convert.into.bool : Kleene3 -> Option Bool` | `Some true` | `None` | `Some false` |
| `Kleene3.test.true : Kleene3 -> Bool` | `true` | `false` | `false` |
| `Kleene3.test.not.false : Kleene3 -> Bool` | `true` | `true` | `false` |

- **The laws of `convert.into.bool`.** It is the partial inverse of `Kleene3.convert.from.bool`: `Kleene3.conversion.retraction` states `Kleene3.convert.into.bool (Kleene3.convert.from.bool b) = Some b`, `Kleene3.conversion.inversion` that `Kleene3.convert.into.bool v = Some b` exactly when `v = Kleene3.convert.from.bool b`, and `Kleene3.conversion.unknown.specification` that it answers `None` exactly for `Kleene3.unknown`.
- **The laws of the two tests.** Each is a threshold of the truth order, so under `Kleene3.testing.truth` and `Kleene3.testing.falsity` each has a `specification` (`Kleene3.test.true v = true` exactly when `v = Kleene3.true`; `Kleene3.test.not.false v = false` exactly when `v = Kleene3.false`), a `conversion` (it gives a `Bool` back from `Kleene3.convert.from.bool`), and commutes with `conjunction` and `disjunction`; `negation` exchanges the two tests. `Kleene3.testing.weakening` states that `test.true` implies `test.not.false`, and `Kleene3.testing.absorption` that `Bool.and (Kleene3.test.not.false v) (Kleene3.test.true v) = Kleene3.test.true v`.
- **The truth order.** `false < unknown < true`, as `Kleene3.TruthLessThan` and `Kleene3.TruthLessThanOrEqualTo`, written `<` and `<=` under `%k3`. `Kleene3.compare` decides it, and `Kleene3.Kleene3_ordered` makes it an `Ordered` instance. In this order `&&` is the minimum and `||` the maximum: `Kleene3.conjunction.minimum` states `v1 && v2 = Ordered.min compare v1 v2`, and `Kleene3.disjunction.maximum` states the same of `||` and `Ordered.max`. `Kleene3.false` is the least value and `Kleene3.true` the greatest: `Kleene3.truth.bottom` states `Kleene3.false <= v`, and `Kleene3.truth.top` states `v <= Kleene3.true`.
- **The Kleene condition.** `Kleene3.negation.Kleene` states `v1 && ! v1 <= v2 || ! v2`: `v1 && ! v1` can only be either `false` or `unknown`, and `v2 || ! v2` can only be either `true` or `unknown`. The laws above hold in every De Morgan algebra; this one does not, and a De Morgan algebra that has it is called a Kleene algebra. Belnap's four-valued logic, with a value for "both true and false" and one for "neither", is a De Morgan algebra where it fails.
- **The information order.** `Kleene3.InformationLessThanOrEqualTo v1 v2`, written `v1 [= v2` under `%k3`, holds when `v1` is `unknown` or `v1` is `v2`: `unknown` carries no information, and `true` and `false` carry all of it. `unknown` is its least element (`Kleene3.information.bottom`), and `true` and `false` are not comparable (`Kleene3.information.incomparability`), so it is a partial order and not a total one. The bilattice literature writes it `<=i` or, more often, `<=k`, beside the truth order `<=t`.

```
 truth order          information order

    true               true       false
     |                     \     /
  unknown                  unknown
     |
   false
```

- **Every connective is monotone in the information order.** The laws under `Kleene3.information.monotonicity`, for `negation`, `conjunction`, `disjunction` and `implication`, state that more information in the arguments never takes information from the result: from `v1 [= v1'` and `v2 [= v2'`, `v1 && v2 [= v1' && v2'`. A result that is known stays the same when an `unknown` argument becomes known, which is why a known argument can decide. The order is not kept strictly: `unknown [= true`, but `unknown && false` and `true && false` are both `false`.
- **Instances.** `Kleene3_and_monoid`, with `Kleene3.true` as its identity, and `Kleene3_or_monoid`, with `Kleene3.false`. Both operations are `Commutative` and `Idempotent`. See [Algebra](algebra.md). `Kleene3.Kleene3_ordered` gives the truth order its order classes, and `Kleene3_information_partial_order` makes the information order a `Order.Partial`. See [Order](order.md). In the truth order, `Kleene3.min` and `Kleene3.max`, which are `&&` and `||`, are the meet and the join of a distributive lattice, as for every ordered type, and `Kleene3_min_max_bounded_lattice` bounds it by `Kleene3.false` and `Kleene3.true`. See [Lattice](lattice.md).
