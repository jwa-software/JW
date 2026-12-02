<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Numbers

`JW.Types` holds seven number types:

| Type | Values | Scope key |
|:---|:---|:---|
| `Nat` | from 1 | `%n` |
| `Nat0` | from 0 | `%n0` |
| `Integer` | every integer | `%z` |
| `Rational` | every fraction | `%q` |
| `Bin` | from 1, in binary | `%b` |
| `Bin0` | from 0, in binary | `%b0` |
| `SignedBin` | every integer, in binary | `%b_signed` |

---

## Conversions

**Every conversion of a type is under its `convert` module**: `<Type>.convert.into.x` goes from the type to `x`, `<Type>.convert.from.x` from `x` to the type, as `Bin0.convert.into.nat0` and `Bin0.convert.from.nat0`. The same holds of every type of `Types` and `Coding` that converts, not only the numbers.

**Upward, without being written.** A `Nat` stands wherever a `Nat0`, an `Integer` or a `Rational` is expected, and so on up; a `Bin` stands wherever a `Bin0` or a `SignedBin` is. So `(numerator x * denominator y)%z` multiplies an `Integer` by a `Nat`. **Every such conversion is still printed** in the goal, as `Integer.Positive (denominator y)`, so a `leibniz` step can be aimed at what the goal shows.

**Downward, by name, into an `Option`**, since there may be no answer: `Nat0.convert.into.nat`, `Integer.convert.into.nat0`, `Integer.convert.into.nat`, `Rational.convert.into.integer`, `Rational.convert.into.nat0` and `Rational.convert.into.nat`. Each is `None` exactly where the value has no counterpart below, such as `Integer.convert.into.nat0` below zero or `Rational.convert.into.integer` at a denominator other than one. Its laws sit in a `narrowing` module:

- `retraction`: going up, then down, gives the value back (`Rational.narrowing.integer.retraction`);
- `specification`: `convert.into.integer x = Some n` holds exactly when `x` is `n`;
- `failure`: when the answer is `None`.

Take the value out with `Option.unwrap_or d o`, which falls back to `d`, or with `Option.unwrap o h`, where `h` proves `~ (o = None)`: nothing fails at run time, so the proof takes the place of the failure. Chain two such steps with `Option.bind o f`, which hands the value to `f` and passes `None` on: `Option.bind (Integer.convert.into.nat0 x) Nat0.convert.into.nat` is `None` below one. `Option.binding.left.identity`, `Option.binding.right.identity` and `Option.binding.associativity` make `Option` a `Monad`, the instance `Option_monad` (see [Collections](collections.md)). `Option.is_some o` and `Option.is_none o` tell the two constructors apart as a `Bool`; `Option.classification.some.specification` states `is_some o = true <-> forsome a, o = Some a`, and `Option.classification.none.specification` states `is_none o = true <-> o = None`.

---

## Arithmetic and literals

Arithmetic is written with each type's notation and scope key, `(a + b)%n`, `(p /. q)%n0`, `(x * y)%q`, `(m && n)%b0`, and goals print the operations by name, `Rational.mul x y`.

**`Nat`, `Nat0` and `Integer` are written in decimal or hexadecimal**: `3%n`, `0x1F%n0`, `(-5)%z`. A closed value prints back in decimal, and `0%n` is refused, `Nat` having no zero.

- Where one of the three types is expected, the key can go: `Nat0.add 3 4`.
- Under `Types.Number.All` a numeral with no key is an `Integer`, `3` and `-3` alike, and a bare `a + b` is `Integer.add`.

**Subtraction is written `x - y` on the types where it is total**, `Integer`, `Rational` and `SignedBin`: `(3 - 5)%z` is `-2`.

- A chain with a `-` is written grouped, `((1 - 2) - 3)%z`, never `(1 - 2 - 3)%z`, though both parse alike.
- `Nat`, `Nat0`, `Bin` and `Bin0` keep `sub` by name, since it answers an `Option` that is `None` where the result would not be in the type, beside `saturating_sub` where the type has it.
- The laws are the same in the three types: `subtraction.specification` (`x - y = x + negate y`), `subtraction.inversion.addition` (`(x + y) - y = x`), `addition.inversion.subtraction` (`(x - y) + y = x`) and `subtraction.right.identity` (`x - 0 = x`). `x - x = 0` follows in two steps, `subtraction.specification` and then `addition.right.inverse`.
- These types spend one constructor per unit, so a `Nat0` or `Integer` literal of 5000 or more stays a call to its parsing function until something computes it, and a `Nat` literal that large, which is built in full, draws a warning.

**`m ^ n` is defined on `Nat`, `Nat0`, `Bin` and `Bin0`**: `(2 ^ 10)%n0` is `1024`, and on `Bin` and `Bin0` it squares once per bit of `n`.

- Each is the power of [`Types.Derived.Power`](algebra.md) at its multiplication: `Power.n.specialization` states `Power.n Nat.mul k m = Nat.power m k`, and `Power.n0.specialization`, `Power.b.specialization` and `Power.b0.specialization` the same for `Nat0`, `Bin` and `Bin0`. Every law of `Power` therefore holds for the four `^`.

**On `Nat0` and `Bin0`, a sum or a product is `0` only for the obvious reason**: `addition.conicality` turns `m + n = 0` into `m = 0 /\ n = 0`, and `multiplication.integrality` turns `m * n = 0` into `m = 0 \/ n = 0`. They make both types conical and integral semirings, `Nat0_conical_semiring` and `Nat0_integral_semiring`, `Bin0_conical_semiring` and `Bin0_integral_semiring` (see [Algebra](algebra.md)). `Nat0` also gives the tropical semiring on `Tropical.Semi.Ring Nat0`, with `Nat0.min` as its sum and `Nat0.add` as its product: `Nat0_tropical_semiring`, with its idempotent, conical and integral variants.

---

## Divisibility and parity

`Nat0` and `Integer` state divisibility and parity as propositions, and decide each with a `Bool` test of the same word: a test answers `true` or `false` by computing, so it can drive a `List.filter` or a `match`, and its `reflection` law states that the answer is the proposition.

| Proposition | Test | Law | Example |
|:---|:---|:---|:---|
| `Divides d n` | `divides d n` | `divisibility.reflection` | `Nat0.divides 3 12` is `true` |
| `Even n` | `is_even n` | `parity.even.reflection` | `Nat0.is_even 7` is `false` |
| `Odd n` | `is_odd n` | `parity.odd.reflection` | `Integer.is_odd (-7)` is `true` |
| `Coprime a b` | `coprime a b` | `coprimality.reflection` | `Nat0.coprime 8 15` is `true` |

- **`Coprime a b` states `gcd a b = 1`**, and `coprime` tests it.
- **Zero divides zero alone**: `Nat0.divides 0 0` is `true`, `Nat0.divides 0 7` is `false`.
- **A positive divisor divides when it leaves no remainder**: `Nat0.divisibility.remainder` states `Divides (+ d) n <-> n %. d = 0`.
- **No number is both even and odd**: `parity.exclusion` states `~ (Even n /\ Odd n)`, beside `parity.totality`, `Even n \/ Odd n`.
- **`Integer` asks `Nat0` about the magnitudes**, since neither divisibility nor parity sees the sign: `Integer.divisibility.magnitude` states `Divides d n <-> Nat0.Divides (| d |) (| n |)`, and `Integer.parity.even.magnitude` and `Integer.parity.odd.magnitude` state the same for `Even` and `Odd`; `Integer.Coprime a b` is `Nat0.gcd (| a |) (| b |) = 1`.

---

## Primes

`Nat0` has primes and composites, each a proposition with a `Bool` test, as above.

| Proposition | Test | Law | Example |
|:---|:---|:---|:---|
| `Prime p`: `1 < p` and every divisor is `1` or `p` | `is_prime p` | `primality.reflection` | `Nat0.is_prime 13` is `true` |
| `Composite n`: some divisor `d` with `1 < d < n` | `is_composite n` | `compositeness.reflection` | `Nat0.is_composite 9` is `true` |

- **The tests divide by trial.** `Nat0.trial n d` asks whether one of `2` to `d + 1` divides `n`, and `Nat0.trial.specification` states it; `is_prime` and `is_composite` try every number from `2` to one below `n`. `0` and `1` are neither prime nor composite.
- **A divisor of a positive number is no larger than it**: `Nat0.divisibility.bound` states `Divides d (+ n) -> d <= + n`, which is why trying up to `n - 1` is enough.
- **Above one, every number is one or the other**: `Nat0.primality.dichotomy` states `1 < n -> Prime n \/ Composite n`.
- **Two is the one even prime**: `Nat0.primality.parity` states `Prime p -> Even p -> p = 2`.
- **A prime shares nothing with what it does not divide**: `Nat0.primality.coprimality` states `Prime p -> ~ Divides p n -> Coprime p n`.
- **Trial division is slow on these unary numbers**: checking `is_prime 997 = true` by reflexivity takes about two minutes, so the tests suit small numbers.

---

## Fibonacci numbers

`Nat0.fibonacci n` is the Fibonacci number `n`, from `fibonacci 0 = 0` and `fibonacci 1 = 1`: `0, 1, 1, 2, 3, 5, 8, 13, ...`, and `Nat0.fibonacci 10` is `55`. It steps a pair of neighbours forward, `Nat0.fibonacci_pair`, so the number `n` takes `n` steps.

- **The start and the rule**: `Nat0.fibonacci.zero`, `Nat0.fibonacci.one`, and `Nat0.fibonacci.recurrence`, `fibonacci (++ (++ n)) = fibonacci (++ n) + fibonacci n`.
- **The sequence never falls**: `Nat0.fibonacci.monotonicity` states `fibonacci n <= fibonacci (++ n)`.
- **Neighbours share no divisor**: `Nat0.fibonacci.coprimality` states `Coprime (fibonacci n) (fibonacci (++ n))`.
- **Addition of indices**: `Nat0.fibonacci.addition` states `fibonacci (++ (m + n)) = fibonacci (++ m) * fibonacci (++ n) + fibonacci m * fibonacci n`.
- **Divisibility carries over**: `Nat0.fibonacci.divisibility` states `Divides m n -> Divides (fibonacci m) (fibonacci n)`.
- **The gcd carries over**: `Nat0.fibonacci.distributivity.over.gcd` states `fibonacci (gcd m n) = gcd (fibonacci m) (fibonacci n)`; the gcd of `fibonacci 12 = 144` and `fibonacci 8 = 21` is `fibonacci 4 = 3`.

---

## Binary numbers

**They compute.** A `Bin` is `Unity` with bits appended at the low end, `b :: 0` for a 0 and `b :: 1` for a 1 (the constructors `AppendZero` and `AppendOne`); `Bin0` adds zero, and `SignedBin` adds a sign. Their arithmetic works bit by bit, so `(10 ^ 11001000)%b0`, two to the power two hundred, reduces in the kernel at once, where a `Nat` that large could not even be written out.

**They are written in binary digits**: `1011%b`, `1011%b0` and `1011%b_signed` are eleven, and `(-1011)%b_signed` is minus eleven. A closed value prints the same way. Any other digit is refused, and so is a `Bin` literal opening with 0. The short key `%b_signed` goes to `SignedBin` because only its literals can carry a sign.

**`Bin` and `Bin0` also read decimal digits**, under a key of their own: `2024%b_decimal` is the same term as `11111101000%b`, and `738944%b0_decimal` the same as `10110100011010000000%b0`. A `Bin` literal opening with 0 is refused here too. A closed value still prints in binary, unless the decimal scope is open.

**Division takes a `Bin` divisor, which is never zero:**

- `(1011 /. 11%b)%b0` is three, and `(1011 %. 11%b)%b0` is two;
- `SignedBin` divides the magnitude and keeps the sign, so `((-1011) /. 11%b)%b_signed` is minus three, and it has no remainder, as `Integer` has none.

**`Bin0` also has:**

- `Bin0.gcd`, by Euclid's algorithm; a quotient or a gcd of two 64-bit numbers reduces in the kernel at once;
- the bitwise `&&`, `||` and `^^`, with `shift_left`, `shift_right` and `test_bit`; `shift_right` is division by a power of two (`Bin0.shift.right.quotient`).

**Their laws are proved through the unary types.** `Bin.convert.into.nat`, `Bin0.convert.into.nat0` and `SignedBin.convert.into.integer` convert each to its counterpart, and the laws go through them (`Bin0.conversion.addition`, `SignedBin.conversion.difference`). The algebraic laws and instances are those of `Nat`, `Nat0` and `Integer`: `SignedBin` is a ring, and its addition an abelian group.

**`SignedBin`'s order meets its arithmetic.** The laws of `<` and `<=` against the operations:

- **addition:** `SignedBin.addition.order.strict.monotonicity` (`y < z -> x + y < x + z`), its `cancellation`, `SignedBin.addition.order.monotonicity` for `<=`, `SignedBin.addition.order.mixed.monotonicity` (`a <= c -> b < d -> a + b < c + d`) and `SignedBin.addition.order.accumulation` (both `<=`);
- **negation and subtraction:** `SignedBin.order.negation.strict.reversal` (`x < y <-> - y < - x`), `SignedBin.order.negation.reversal` for `<=`, and `SignedBin.order.subtraction.{left.monotonicity, right.antitonicity, positivity}`;
- **the successor:** `SignedBin.order.increment.{extensivity, specification, adjacency}`, `SignedBin.order.decrement.extensivity` and `SignedBin.order.discreteness` (`x < y + 1 <-> x <= y`);
- **signs:** `SignedBin.order.sign.negativity` (`Negative p < 0`) and `SignedBin.order.sign.positivity` (`0 < Positive p`), and `SignedBin.order.embedding.{preservation, nonnegativity}` for a `Bin0` read as a `SignedBin`;
- **multiplication:** `SignedBin.multiplication.left.order.strict.{monotonicity, reversal}` (by a positive factor, by a negative one), `SignedBin.multiplication.left.order.monotonicity`, `SignedBin.multiplication.left.negation` and the signs of a product, `SignedBin.multiplication.sign.*`; `Bin0.multiplication.left.order.strict.monotonicity` is the same law for `Bin0`;
- **comparison, minimum and maximum:** `SignedBin.comparison.{translation, negation}`, `SignedBin.minimum.left.distributivity.addition`, `SignedBin.maximum.left.distributivity.addition` and `SignedBin.minimum.duality`.

**`Bin0`'s order meets its arithmetic** in the same way, with no sign to track:

- **the least number:** `Bin0.order.minimum` (`0 <= n`);
- **addition:** `Bin0.addition.right.order.extensivity` (`n <= m + n`), `Bin0.addition.order.monotonicity` (`m <= n -> k + m <= k + n`), its `cancellation`, `Bin0.addition.order.strict.monotonicity` (`a <= c -> b < d -> a + b < c + d`) and `Bin0.addition.order.accumulation` (both `<=`);
- **the successor:** `Bin0.order.succession` (`m < n -> m + 1 <= n`) and `Bin0.order.discreteness` (`n < 1 -> n = 0`);
- **multiplication:** `Bin0.multiplication.left.order.strict.monotonicity` (by a positive factor) and `Bin0.multiplication.left.order.monotonicity`, which needs no premise on the factor;
- **division:** `Bin0.division.characterization` (`m * d <= n <-> m <= n /. d`);
- **positional numbers:** for a count `q` of units `k` and a rest `r < k`, `Bin0.order.positional.boundedness` (`q < b -> k * q + r < k * b`) and `Bin0.order.positional.monotonicity` (`q1 < q2 -> k * q1 + r1 < k * q2 + r2`, whatever `r2`).
