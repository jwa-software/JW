<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Algebra

`Principia.Algebra` holds fourteen classes, and one type built on them, `Tropical.Semi.Ring`. Each class names the laws an operation obeys, so that a proof asks for a law by one name whatever the type:

| Class | Holds | Adds the law |
|:---|:---|:---|
| `Magma op` | -- | -- |
| `Semi.Group op` | `Magma op` | `associativity` |
| `Monoid op e` | `Semi.Group op` | `identity` |
| `Group op e inv` | `Monoid op e` | `inverse` |
| `Commutative op` | -- | `commutativity` |
| `Idempotent op` | -- | `idempotence` |
| `Monoid.Abelian op e` | `Monoid op e` and `Commutative op` | -- |
| `Group.Abelian op e inv` | `Group op e inv` and `Commutative op` | -- |
| `Cancellative op` | -- | `cancellativity` |
| `Semi.Ring add zero mul one` | `Monoid.Abelian add zero` and `Monoid mul one` | `distributivity`, `annihilation` |
| `Semi.Ring.Idempotent add zero mul one` | `Semi.Ring add zero mul one` and `Idempotent add` | -- |
| `Semi.Ring.Conical add zero mul one` | `Semi.Ring add zero mul one` | `conicality` |
| `Semi.Ring.Integral add zero mul one` | `Semi.Ring add zero mul one` | `integrality` |
| `Ring add zero negate mul one` | `Group.Abelian add zero negate` and `Monoid mul one` | `distributivity` |

- **A class is about an operation, not about a type.** `Monoid Nat0.add Nat0.Zero` and `Monoid Nat0.mul Nat.One` are two instances on the one type `Nat0`.
- **A class is a proposition, and its fields are its laws.** A field is read behind the name of its class: `Monoid.identity`, `Group.inverse`.
- **A class gives the laws of the classes it holds.** With a `Group` in hand, `Monoid.identity` and `Semi.Group.associativity` are found without being asked for.

`From Principia Require Import Algebra.All` brings the fourteen classes. An instance comes with the file of its type, `Nat0_add_monoid` with `Nat0`. The examples on this page are written under the key of their number type, `%n0` for `Nat0` and `%z` for `Integer`.

---

## Semi.Group

- **The problem.** A sum of three numbers needs no parentheses: `(2 + 3) + 4` and `2 + (3 + 4)` are both `9`. A proof that regroups a sum, a product or a concatenation needs that fact, under one name for every operation.
- **The class.** `Semi.Group op` has one law, `Semi.Group.associativity`: `op (op x y) z = op x (op y z)`. It holds `Magma op`, the class below it, which states no law: an `op : A -> A -> A` is closed on `A` by its type, so every operation is a magma, through the instance `Operation_magma`, and a `Semi.Group` instance never gives that field by hand.
- **Instances.** `Nat_add_semigroup` for `+` on `Nat`, and `Nat0_min_semigroup` for `Nat0.min`; `min` and `max` of every type with an `Ordered` instance, by `Ordered_min_semigroup` and `Ordered_max_semigroup`. Every monoid below is a semigroup as well, and so are the meet and the join of every [lattice](lattice.md) whose order is a partial order, by `Lattice_meet_semi_group` and `Lattice_join_semi_group`.
- **In a proof.** `Semi.Group.associativity x y z` is that equation for the operation of the goal.
- **Laws.** `Semi.Group.reassociation w x y z` regroups four operands around the middle two: `op (op w x) (op y z) = op w (op (op x y) z)`.
- **What it does not say.** That some value changes nothing. `Nat` starts at `1`, so no `Nat` added to `5` gives `5`; and a value that `Nat0.min` leaves every number unchanged with would have to be at least every number. These two operations are semigroups and not monoids.

---

## Monoid

- **The problem.** An operation over a whole list needs an answer for the empty list: the sum of no numbers is `0`, the product of none is `1`, the join of no strings is `""`. Each of these values changes nothing where it is used: `0 + 5` and `5 + 0` are both `5`.
- **The class.** `Monoid op e` holds `Semi.Group op` and adds `Monoid.identity`: `op e x = x /\ op x e = x`, both sides in one field.
- **Instances.** One type has several. `Nat0_add_monoid` is `+` with `0`, `Nat0_mul_monoid` is `*` with `1`, and `Nat0_max_monoid` is `Nat0.max` with `0`. `Bool_and_monoid` is `Bool.and` with `true`, and `Bool_or_monoid` is `Bool.or` with `false`; `Kleene3_and_monoid` and `Kleene3_or_monoid` are the same on `Kleene3`, with `Kleene3.true` and `Kleene3.false`. `List_concat_monoid` is `++` with `[]`, and `Ascii_String_concat_monoid` and `Utf8_String_concat_monoid` are `++` with `""`. `Option_adjoin_monoid` gives every semigroup an identity: `Option.adjoin op` combines two `Some` values by `op`, and `None` leaves the other side as it is, so `Option.adjoin (Ordered.min compare)` is a minimum that has a value, `None`, over no element at all.
- **In a proof.** `Monoid.identity x` gives the two equations as a conjunction.
- **Laws.**
  - **The identity is unique.** `Monoid.identity.uniqueness.left`: a value `e'` with `op e' x = x` for every `x` is `e`; `Monoid.identity.uniqueness.right` is the same for `op x e' = x`.
  - **Under cancellation, one operand is enough.** With a `Cancellative op` instance as well, `Monoid.identity.criterion.left` turns `op y x = x` for a single `x` into `y = e`, and `Monoid.identity.criterion.right` does the same for `op x y = x`. `Monoid.identity.criterion.idempotence` turns `op x x = x` into `x = e`: `0` is the only `Nat0` with `0 + 0 = 0`.
  - **Inverses agree.** `Monoid.inverse.agreement`: from `op y x = e` and `op x z = e`, `y = z`. A value that undoes `x` from the left and one that undoes it from the right are the same value.
- **Powers.** `x` combined with itself `n` times is in `Types.Derived.Power`, not here, since its count is a number and `Algebra` sees no numbers. `Power.nat0 op e n x` counts with a `Nat0` and is `e` at `0`: `Power.nat0 Nat0.add 0 3 4` is `12`. `Power.nat0.fast` counts with a `Nat0.Fast` and squares once per bit, and `Power.nat` and `Power.nat.fast` count from one with a `Nat` and a `Nat.Fast`, so they need only a `Semi.Group`. The laws, under each: `exponent.addition`, `op (power a x) (power b x) = power (a + b) x`; `exponent.multiplication`, `power b (power a x) = power (a * b) x`; `identity`, `power n e = e`; `distributivity`, with a `Commutative op`; `idempotence`, with an `Idempotent op`; and `replication`, a power as a fold over `List.replicate`. They are proved for `nat` and `nat0`, and `Power.nat.fast.conversion` and `Power.nat0.fast.conversion` carry them to the binary counts. `idempotence` is stated for `nat.fast` and `nat0.fast` too, since it needs no associativity and the conversions do. `Power.nat0.support` and `Power.nat0.fast.support` put `idempotence` another way: under an `Idempotent op`, `Power.nat0 op e a x` is `Power.nat0 op e (Support.indicator 0 1 a) x`, and likewise for `Power.nat0.fast`, since only whether `a` is `0` matters.
- **What it does not say.** That the operands change places: `("ab" ++ "c")%a` is `"abc"` and `("c" ++ "ab")%a` is `"cab"`. Nor that an operation can be undone: no `Nat0` added to `3` gives `0`.

---

## Group

- **The problem.** To solve `x + 3 = 5`, take `3` away on both sides. That needs a value that undoes `3`: `(- 3) + 3` is `0`. `Nat0` has no such value, and `Integer` has one for every number.
- **The class.** `Group op e inv` holds `Monoid op e` and adds `Group.inverse`: `op (inv x) x = e /\ op x (inv x) = e`.
- **Instances.** `Integer_add_group` and `Rational_add_group`, with `negate`. `U8_add_group` and the other fixed-width integers, whose sum wraps: `U8.negate 1` is `255`. `Bool_xor_group`, where each value undoes itself: `Bool.xor true true` is `false`.
- **In a proof.** `Group.inverse x` gives the two equations as a conjunction.
- **Laws.**
  - **An operand and its inverse side by side undo each other.** `Group.inversion.left.outer x y` is `op (inv x) (op x y) = y` and `Group.inversion.left.inner x y` is `op x (op (inv x) y) = y`; `Group.inversion.right.outer x y` is `op (op y x) (inv x) = y` and `Group.inversion.right.inner x y` is `op (op y (inv x)) x = y`. The last word says where the inverse stands.
  - **Every group is cancellative.** `Group.cancellativity` is the field of `Cancellative`, and the instance `Group_cancellative` gives a `Cancellative op` from every `Group op e inv`.
  - **An equation has one solution.** `Group.solution.left a x b`: `op a x = b <-> x = op (inv a) b`. `Group.solution.right a x b`: `op x a = b <-> x = op b (inv a)`. In `Integer`, `3 + x = 5` holds exactly when `x` is `-3 + 5`, which is `2`.
  - **The inverse is unique.** `Group.inversion.uniqueness.left` turns `op x y = e` into `x = inv y`, and `Group.inversion.uniqueness.right` into `y = inv x`. `Group.inversion.symmetry x y`: `op x y = e <-> op y x = e`, so an inverse from one side is one from both.
  - **Inverting.** `Group.inversion.involution x`: `inv (inv x) = x`. `Group.inversion.identity`: `inv e = e`. `Group.inversion.injectivity` turns `inv x = inv y` into `x = y`. `Group.inversion.triviality x`: `inv x = e <-> x = e`.
  - **The inverse of a product reverses its factors.** `Group.inversion.reversal x y`: `inv (op x y) = op (inv y) (inv x)`. Putting on socks and then shoes is undone by taking off the shoes first.
- **What it does not say.** That the operands change places; that is `Group.Abelian`. Nor anything of a second operation: `*` on `Integer` is a monoid, `Integer_mul_monoid`, and no group, since no `Integer` multiplied by `2` gives `1`.

---

## Commutative

- **The problem.** `2 + 3` and `3 + 2` are both `5`: the operands change places. Not every operation allows it: `(5 - 3)%z` is `2`, and `(3 - 5)%z` is `-2`.
- **The class.** `Commutative op` has one field, `Commutative.commutativity`: `op x y = op y x`.
- **Instances.** `+` and `*` of the number types and of the fixed-width integers, as `Nat0_add_commutative` and `Nat0_mul_commutative`; `min` and `max`, as `Nat0_min_commutative`, and for every type with an `Ordered` instance by `Ordered_min_commutative` and `Ordered_max_commutative`; `Option.adjoin op` of a commutative `op`, by `Option_adjoin_commutative`; the `and`, `or` and `xor` of `Bool`, `Bit` and `Byte`, as `Bool_and_commutative`; the `and` and `or` of `Kleene3`, as `Kleene3_and_commutative`; and the meet and the join of every lattice whose order is a partial order, by `Lattice_meet_commutative` and `Lattice_join_commutative`.
- **In a proof.** `Commutative.commutativity x y` is that equation for the operation of the goal.
- **Laws.** Each one asks for a `Semi.Group op` instance as well, which every `Monoid.Abelian` and `Group.Abelian` gives.
  - `Commutative.left.commutativity x y z`: `op x (op y z) = op y (op x z)`, the two outer operands trade places.
  - `Commutative.right.commutativity x y z`: `op (op x y) z = op (op x z) y`.
  - `Commutative.interchange w x y z`: `op (op w x) (op y z) = op (op w y) (op x z)`, the medial law: `(1 + 2) + (3 + 4)` and `(1 + 3) + (2 + 4)` are both `10`.
- **What it does not say.** Anything else. It holds no other class, so it gives neither associativity nor an identity.

---

## Idempotent

- **The problem.** `max 3 3` is `3`, and `true || true` is `true`: an operand combined with itself comes back unchanged. `3 + 3` is `6`, so not every operation allows it.
- **The class.** `Idempotent op` has one field, `Idempotent.idempotence`: `op x x = x`.
- **Instances.** `min` and `max` of every type with an `Ordered` instance, by the two instances `Ordered_min_idempotent` and `Ordered_max_idempotent` in `Types.Typeclass.Ordered`, so `Nat0`, `Integer`, `Rational`, `U8` and `Date` are among them; the `and` and `or` of `Bool`, `Bit`, `Byte`, `Nat0.Fast` and `Kleene3`, as `Bool_and_idempotent`; and the meet and the join of every lattice whose order is a partial order, by `Lattice_meet_idempotent` and `Lattice_join_idempotent`; and `Option.adjoin op` of an idempotent `op`, by `Option_adjoin_idempotent`. `xor` has none: `true ^^ true` is `false`.
- **In a proof.** `Idempotent.idempotence x` is that equation for the operation of the goal.
- **What it does not say.** Anything else. It holds no other class: an idempotent monoid is a `Monoid op e` together with an `Idempotent op`, as a commutative one is a `Monoid op e` together with a `Commutative op`.

---

## Monoid.Abelian and Group.Abelian

- **The problem.** To reorder a sum of several numbers, a proof regroups and swaps, so it needs associativity and commutativity together. "Abelian" is the name for a monoid or a group whose operands change places.
- **The class.** `Monoid.Abelian op e` holds `Monoid op e` and `Commutative op`, and `Group.Abelian op e inv` holds `Group op e inv` and `Commutative op`. Neither adds a law.
- **Instances.** `Nat0_add_abelian_monoid`, and `Integer_add_abelian_group` and `Rational_add_abelian_group`. Each fixed-width integer has an abelian group for its `+`. `Option_adjoin_abelian_monoid` gives `Option.adjoin op` with `None` from a commutative semigroup `op`: instance search composes no `Monoid.Abelian` from a `Monoid` and a `Commutative`, so this one is declared.
- **In a proof.** The fields of the classes held are found from the one instance: `Monoid.identity`, `Commutative.commutativity`, and `Group.inverse` for a group. The instance `Group_Abelian_abelian_monoid` gives an `Monoid.Abelian op e` from every `Group.Abelian op e inv`.
- **Laws.** `Group.Abelian.inversion.homomorphism x y`: `inv (op x y) = op (inv x) (inv y)`. With commuting operands the factors keep their order: `-(2 + 3)` is `-2 + -3`.
- **What it does not say.** That a second operation exists; that is `Semi.Ring` and `Ring`.

---

## Cancellative

- **The problem.** From `3 + y = 3 + z`, a proof concludes `y = z`. That step is not free: `0 * 1` and `0 * 2` are both `0`, and `1` is not `2`.
- **The class.** `Cancellative op` has one field, `Cancellative.cancellativity`: `(op x y = op x z -> y = z) /\ (op x y = op z y -> x = z)`, an operand cancelled on the left and on the right.
- **Instances.** `Nat0_add_cancellative` for `+`. `Nat_add_cancellative` and `Nat_mul_cancellative`: `*` cancels on `Nat`, which has no `0`, and has no instance on `Nat0`. `Group_cancellative` gives one for every `Group`, so `+` on `Integer`, `Rational`, `U8` and the other fixed-width integers cancels too.
- **In a proof.** `Cancellative.cancellativity x y z` gives the two implications as a conjunction.
- **What it does not say.** That a value undoes another: `+` on `Nat0` cancels with no negative numbers.

---

## Semi.Ring

- **The problem.** Arithmetic has two operations that work together: `2 * (3 + 4)` and `2 * 3 + 2 * 4` are both `14`, and `0 * 5` is `0`. Neither fact is about `+` alone or about `*` alone.
- **The class.** `Semi.Ring add zero mul one` holds `Monoid.Abelian add zero` and `Monoid mul one`. It adds `Semi.Ring.distributivity`, `mul x (add y z) = add (mul x y) (mul x z) /\ mul (add y z) x = add (mul y x) (mul z x)`, and `Semi.Ring.annihilation`, `mul zero x = zero /\ mul x zero = zero`.
- **Instances.** `Nat0_semiring` and `Nat0_Fast_semiring`, the two number types that start at `0`, and `Bool_or_and_semiring`, with `||` as its sum and `&&` as its product. `Bool` has a second semiring through `Bool_ring`, whose sum is `^^`.
- **In a proof.** `Semi.Ring.distributivity x y z` and `Semi.Ring.annihilation x`. `Monoid.identity` serves both operations: the goal decides whether it is `0 + n = n` or `1 * n = n`.
- **Laws.** `Semi.Ring.expansion w x y z` multiplies out a product of two sums: `mul (add w x) (add y z) = add (add (mul w y) (mul w z)) (add (mul x y) (mul x z))`, so `(1 + 2) * (3 + 4)` is `3 + 4 + 6 + 8`, which is `21`.
- **Homomorphisms.** `Semi.Ring.Homomorphism add zero mul one add' zero' mul' one' f` says that `f` carries one semiring's operations to another's. Its two fields are `Semi.Ring.Homomorphism.additivity`, `(forall x y, f (add x y) = add' (f x) (f y)) /\ f zero = zero'`, and `Semi.Ring.Homomorphism.multiplicativity`, the same for `mul` and `one`. Like `Commutative`, it names the operations only, and it holds no `Semi.Ring` of either side. `Semi.Ring.Homomorphism.identity` makes `fun x . x` one, and `Semi.Ring.Homomorphism.composition` makes `fun x . g (f x)` one when `f` and `g` are. The library declares no instance of it: a homomorphism is stated where it is proved.
- **Conical semirings.** `Semi.Ring.Conical add zero mul one` holds a `Semi.Ring add zero mul one` and adds `Semi.Ring.Conical.conicality`, `add x y = zero -> x = zero /\ y = zero`: a sum is `0` only when both terms are. The instances are `Nat0_conical_semiring`, `Nat0_Fast_conical_semiring` and `Bool_or_and_conical_semiring`, each from a law of its type, such as `Nat0.addition.conicality`. No ring is conical unless it is trivial, since `add x (negate x)` is `zero` for every `x`.
- **Integral semirings.** `Semi.Ring.Integral add zero mul one` holds a `Semi.Ring add zero mul one` and adds `Semi.Ring.Integral.integrality`, `mul x y = zero -> x = zero \/ y = zero`: a product is `0` only when a factor is. The instances are `Nat0_integral_semiring`, `Nat0_Fast_integral_semiring` and `Bool_or_and_integral_semiring`, such as from `Nat0.multiplication.integrality`. The two classes are apart because either holds without the other: `Integer` with `+` and `*` is integral and not conical.
- **Idempotent semirings.** `Semi.Ring.Idempotent add zero mul one` holds a `Semi.Ring add zero mul one` and an `Idempotent add`: `add x x = x`. `min` with `+`, `max` with `*`, and `||` with `&&` are such semirings; the instance is `Bool_or_and_idempotent_semiring`. No ring is one unless it is trivial: an inverse `y` of `x` under `add` gives `x = add x (add x y) = add x y = zero`.
- **Support.** Whether a value is `zero` is in `Types.Derived.Support`, not here, since the answer is a `Bool`. The constants are arguments, and the test of equality comes from a `Comparable` instance:
  - `Support.test zero x` is `true` when `x` is not `zero`. `Support.testing.reflection` and `Support.testing.refutation` state it both ways. `Support.testing.homomorphism`: in a semiring that is conical and integral, with `one <> zero`, `Support.test zero` is a `Semi.Ring.Homomorphism` into `Bool.or false Bool.and true`.
  - `Support.iverson zero one b` is `one` for `true` and `zero` for `false`. `Support.indicator zero one x` is `one` where `x` is not `zero` and `zero` where it is, and `Support.complement.indicator` the other way round: `Support.indicator 0 1 7` is `1`.
  - A map whose values lie in a semiring is read through `Map.Sorted.Annotated`, in [Collections](collections.md): its sums, pushforward and convolution, with the laws that tie them to `plus` and `times`.
  - In every semiring: `Support.indicator.specification`, `indicator x = zero <-> x = zero`; `Support.indicator.idempotence`, `indicator (indicator x) = indicator x /\ mul (indicator x) (indicator x) = indicator x`; and `Support.indicator.complementarity`, the indicator and its complement add to `one` and multiply to `zero`.
- **What it does not say.** That a sum can be undone; that is `Ring`. Nor that the factors change places: `Nat0_mul_commutative` is an instance of its own.

---

## Ring

- **The problem.** With negative numbers, every sum can be undone, and the two operations still work together: `Integer` adds, negates and multiplies.
- **The class.** `Ring add zero negate mul one` holds `Group.Abelian add zero negate` and `Monoid mul one`, and adds `Ring.distributivity`, the same two equations as `Semi.Ring.distributivity`.
- **Instances.** `Integer_ring`, `Rational_ring` and `Bin_Signed_ring`. `U8_ring` and the other fixed-width integers, whose arithmetic wraps: `(200 + 100)%u8` is `44`. `Bool_ring`, `Bit_ring` and `Byte_ring`, with `xor` as the sum and `and` as the product.
- **In a proof.** `Ring.distributivity x y z`, and the fields of the classes held: `Group.inverse`, `Commutative.commutativity` for the sum, `Monoid.identity` for both operations. The instance `Ring_semiring` gives a `Semi.Ring add zero mul one` from every `Ring`, so the laws of `Semi.Ring` hold in every ring.
- **Laws.**
  - **Zero annihilates.** `Ring.annihilation x`: `mul zero x = zero /\ mul x zero = zero`. A ring does not assume it: `0 * x` is `(0 + 0) * x`, which is `0 * x + 0 * x`, and the only value equal to twice itself is `0`.
  - **Negation passes through a product.** `Ring.multiplication.left.negation x y`: `mul (negate x) y = negate (mul x y)`, and `Ring.multiplication.right.negation x y`: `mul x (negate y) = negate (mul x y)`. `Ring.multiplication.negation.double x y`: `mul (negate x) (negate y) = mul x y`, so `-2 * -3` is `6`; `Ring.multiplication.negation.identity`: `mul (negate one) (negate one) = one`.
  - **Negation is a product with `negate one`.** `Ring.negation.specification.left x`: `negate x = mul (negate one) x`, and `Ring.negation.specification.right x`: `negate x = mul x (negate one)`.
  - **Distributivity over a difference.** `Ring.multiplication.distributivity.over.difference x y z`: `mul x (add y (negate z)) = add (mul x y) (negate (mul x z))`, and the same on the right, both sides in one conjunction as in `Ring.distributivity`.
  - **A ring with `one = zero` has one value.** `Ring.triviality x` turns `one = zero` into `x = zero`.
- **What it does not say.** That a product can be undone: no `Integer` is half of `1`. That the factors change places.

---

## Tropical.Semi.Ring

- **The problem.** The shortest route through a graph adds the lengths along a path and keeps the smaller of two paths. `min` and `+` follow the laws of a semiring, with `min` as the sum and `+` as the product, except that the sum has no zero: no number is larger than every other.
- **The type.** `Tropical.Semi.Ring A` is `A` and one more value, `Tropical.Semi.Ring.Infinity`, beside `Tropical.Semi.Ring.Finite a`. It is a type, not a class, and it is built for any `A`.
- **The operations.** `Tropical.Semi.Ring.add min x y` is `min` on two finite values, and `Infinity` changes nothing: `add Nat0.min (Finite 3) (Finite 5)` is `Finite 3`. `Tropical.Semi.Ring.mul plus x y` is `plus` on two finite values, and `Infinity` when either is: `mul Nat0.add (Finite 3) (Finite 5)` is `Finite 8`.
- **When it is a semiring.** `Tropical_Semi_Ring_semiring d` gives `Semi.Ring (add min) Infinity (mul plus) (Finite zero)` from a `Semi.Group min`, a `Commutative min`, a `Monoid.Abelian plus zero`, and `d`, the law that `plus` distributes over `min`: `plus a (min b c) = min (plus a b) (plus a c)`. `d` is an argument, not a class, so a type gives its own instance from it. `Tropical_Semi_Ring_idempotent_semiring d` asks for an `Idempotent min` as well, and `Tropical_Semi_Ring_conical_semiring d` and `Tropical_Semi_Ring_integral_semiring d` ask for nothing more: a sum or a product of finite values is finite.
- **Instances.** `Nat0_tropical_semiring` and its three variants, `Nat0_tropical_idempotent_semiring`, `Nat0_tropical_conical_semiring` and `Nat0_tropical_integral_semiring`, from `Nat0.minimum.left.distributivity.addition`.
- **Laws.** Under `Tropical.Semi.Ring`: `addition.associativity`, `addition.commutativity`, `addition.identity`, `addition.idempotence`, `addition.conicality`, and `multiplication.associativity`, `multiplication.commutativity`, `multiplication.identity`, `multiplication.annihilation`, `multiplication.integrality`, `multiplication.distributivity.over.addition`. Each asks only for the class of `min` or `plus` it needs.
- **In a file.** Inside `Module Tropical`, the name `Semi.Ring` is `Tropical.Semi.Ring`, so the instances are declared after it. A file that writes `Import Tropical` loses the short name of the class the same way.

---

## Using a class in a proof

At a concrete operation, the instance is found from the goal. A law stated over a class is proved once and holds at every instance:

```
From Principia Require Import Algebra.All.
From Principia Require Import Coding.All.

Definition zero_changes_nothing
  : forall (n : Nat0), (0 + n = n /\ n + 0 = n)%n0
  := fun (n : Nat0) . Monoid.identity n.

Theorem neutrality
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A),
      op e (op x e) = x.
Proof.
  intros A op e M x.
  match (Monoid.identity &x) with | left right end.
  leibniz &right in |- *.
  ipso &left.
Qed.

Definition neutrality_of_addition
  : forall (n : Nat0), (0 + (n + 0) = n)%n0
  := fun (n : Nat0) . neutrality n.

Definition neutrality_of_strings
  : forall (s : Ascii.String), ("" ++ (s ++ ""))%a = s
  := fun (s : Ascii.String) . neutrality s.
```

`neutrality` names no type. `neutrality_of_addition` and `neutrality_of_strings` are that one proof at `Nat0_add_monoid` and at `Ascii_String_concat_monoid`, each instance found from the operation in the statement.
