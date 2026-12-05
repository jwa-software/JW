<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Numbers

`Principia.Types` holds eight number types:

| Type | Values | Scope key |
|:---|:---|:---|
| `Nat` | from 1 | `%n` |
| `Nat0` | from 0 | `%n0` |
| `Integer` | every integer | `%z` |
| `Rational` | every fraction | `%q` |
| `Nat.Fast` | from 1, in binary | `%nat_fast` |
| `Nat0.Fast` | from 0, in binary | `%nat0_fast` |
| `Bin.Signed` | every integer, in binary | `%b` |
| `Rational.Fast` | every fraction, a `Bin.Signed` over a `Nat.Fast` | `%q_fast` |

---

## Conversions

**Every conversion of a type is under its `convert` module**: `<Type>.convert.into.x` goes from the type to `x`, `<Type>.convert.from.x` from `x` to the type, as `Nat0.Fast.convert.into.nat0` and `Nat0.Fast.convert.from.nat0`. The same holds of every type of `Types` and `Coding` that converts, not only the numbers.

**Upward, without being written.** A `Nat` stands wherever a `Nat0`, an `Integer` or a `Rational` is expected, and so on up; a `Nat.Fast` stands wherever a `Nat0.Fast` or a `Bin.Signed` is. So `(numerator x * denominator y)%z` multiplies an `Integer` by a `Nat`. **Every such conversion is still printed** in the goal, as `Integer.Positive (denominator y)`, so a `leibniz` step can be aimed at what the goal shows.

**Downward, by name, into an `Option`**, since there may be no answer: `Nat0.convert.into.nat`, `Integer.convert.into.nat0`, `Integer.convert.into.nat`, `Rational.convert.into.integer`, `Rational.convert.into.nat0` and `Rational.convert.into.nat`. Each is `None` exactly where the value has no counterpart below, such as `Integer.convert.into.nat0` below zero or `Rational.convert.into.integer` at a denominator other than one. Its laws sit in a `narrowing` module:

- `retraction`: going up, then down, gives the value back (`Rational.narrowing.integer.retraction`);
- `specification`: `convert.into.integer x = Some n` holds exactly when `x` is `n`;
- `failure`: when the answer is `None`.

Take the value out with `Option.unwrap.or d o`, which falls back to `d`, or with `Option.unwrap o h`, where `h` proves `~ (o = None)`: nothing fails at run time, so the proof takes the place of the failure. Chain two such steps with `Option.bind o f`, which hands the value to `f` and passes `None` on: `Option.bind (Integer.convert.into.nat0 x) Nat0.convert.into.nat` is `None` below one. `Option.binding.left.identity`, `Option.binding.right.identity` and `Option.binding.associativity` make `Option` a `Monad`, the instance `Option_monad` (see [Collections](collections.md)). `Option.test.some o` and `Option.test.none o` tell the two constructors apart as a `Bool`; `Option.classification.some.specification` states `test.some o = true <-> forsome a, o = Some a`, and `Option.classification.none.specification` states `test.none o = true <-> o = None`.

---

## Arithmetic and literals

Arithmetic is written with each type's notation and scope key, `(a + b)%n`, `(p /. q)%n0`, `(x * y)%q`, `(m && n)%nat0_fast`, and goals print the operations by name, `Rational.mul x y`.

**`Nat`, `Nat0` and `Integer` are written in decimal or hexadecimal**: `3%n`, `0x1F%n0`, `(-5)%z`. A closed value prints back in decimal, and `0%n` is refused, `Nat` having no zero.

- Where one of the three types is expected, the key can go: `Nat0.add 3 4`.
- Under `Types.Number.All` a numeral with no key is an `Integer`, `3` and `-3` alike, and a bare `a + b` is `Integer.add`.

**Subtraction is written `x - y` on the types where it is total**, `Integer`, `Rational` and `Bin.Signed`: `(3 - 5)%z` is `-2`.

- A chain with a `-` is written grouped, `((1 - 2) - 3)%z`, never `(1 - 2 - 3)%z`, though both parse alike.
- `Nat`, `Nat0`, `Nat.Fast` and `Nat0.Fast` keep `sub` by name, since it answers an `Option` that is `None` where the result would not be in the type, beside `sub.saturating` where the type has it.
- The laws are the same on `Integer` and `Rational`, and reach `Bin.Signed` through `mutatis mutandis`: `subtraction.specification` (`x - y = x + negate y`), `subtraction.inversion.addition` (`(x + y) - y = x`), `addition.inversion.subtraction` (`(x - y) + y = x`) and `subtraction.right.identity` (`x - 0 = x`). `x - x = 0` follows in two steps, `subtraction.specification` and then `addition.right.inverse`.
- These types spend one constructor per unit, so a `Nat0` or `Integer` literal of 5000 or more stays a call to its parsing function until something computes it, and a `Nat` literal that large, which is built in full, draws a warning.

**`Rational.abs x` is the absolute value**, `negate x` below zero and `x` otherwise, a `Rational` again, where `Integer.abs` and `Bin.Signed.abs` answer the unsigned type. `Rational.magnitude.identity` states `0 <= x -> abs x = x`, `Rational.magnitude.nonnegativity` states `0 <= abs x`, and `Rational.negation.magnitude` states `abs (- x) = abs x`.

**`m ^ n` is defined on `Nat`, `Nat0`, `Nat.Fast` and `Nat0.Fast`**: `(2 ^ 10)%n0` is `1024`, and on `Nat.Fast` and `Nat0.Fast` it squares once per bit of `n`.

- Each is the power of [`Types.Derived.Power`](algebra.md) at its multiplication: `Power.nat.specialization` states `Power.nat Nat.mul k m = Nat.power m k`, and `Power.nat0.specialization`, `Power.nat.fast.specialization` and `Power.nat0.fast.specialization` the same for `Nat0`, `Nat.Fast` and `Nat0.Fast`. Every law of `Power` therefore holds for the four `^`.

**On `Nat0` and `Nat0.Fast`, a sum or a product is `0` only for the obvious reason**: `addition.conicality` turns `m + n = 0` into `m = 0 /\ n = 0`, and `multiplication.integrality` turns `m * n = 0` into `m = 0 \/ n = 0`. They make both types conical and integral semirings, `Nat0_conical_semiring` and `Nat0_integral_semiring`, `Nat0_Fast_conical_semiring` and `Nat0_Fast_integral_semiring` (see [Algebra](algebra.md)). `Nat0` also gives the tropical semiring on `Tropical.Semi.Ring Nat0`, with `Nat0.min` as its sum and `Nat0.add` as its product: `Nat0_tropical_semiring`, with its idempotent, conical and integral variants.

---

## Divisibility and parity

`Nat0` and `Integer` state divisibility and parity as propositions, and decide each with a `Bool` test of the same word: a test answers `true` or `false` by computing, so it can drive a `List.filter` or a `match`, and its `reflection` law states that the answer is the proposition.

| Proposition | Test | Law | Example |
|:---|:---|:---|:---|
| `Divides d n` | `divides d n` | `divisibility.reflection` | `Nat0.divides 3 12` is `true` |
| `Even n` | `test.even n` | `parity.even.reflection` | `Nat0.test.even 7` is `false` |
| `Odd n` | `test.odd n` | `parity.odd.reflection` | `Integer.test.odd (-7)` is `true` |
| `Coprime a b` | `coprime a b` | `coprimality.reflection` | `Nat0.coprime 8 15` is `true` |

- **`Coprime a b` states `gcd a b = 1`**, and `coprime` tests it.
- **`Nat0.lcm a b` is the least common multiple**, `0` when either is `0`: `Nat0.lcm 4 6` is `12`. `Nat0.lcm.left.divisibility` and `Nat0.lcm.right.divisibility` state that `a` and `b` divide it, `Nat0.lcm.universality` that it divides every common multiple, and `Nat0.lcm.product` states `gcd a b * lcm a b = a * b`, beside `Nat0.lcm.commutativity`, `Nat0.lcm.left.annihilation` (`lcm 0 a = 0`) and `Nat0.lcm.right.annihilation` (`lcm a 0 = 0`). `Nat0.lcm.left.distributivity.gcd` states `gcd a (lcm b c) = lcm (gcd a b) (gcd a c)`.
- **Divisibility is a lattice**, with `gcd` as its meet and `lcm` as its join, from `1` up to `0`: the theorems `Nat0.lattice.divisibility`, `Nat0.lattice.divisibility.bounded` and `Nat0.lattice.divisibility.distributive`. They are not instances, so the lattice found for `Nat0` stays the one of `<=`, `Nat0_min_max_bounded_below_lattice` from `0` (`Nat0.order.bottom`, `0 <= n`), and a proof passes divisibility by name. See [Lattice](lattice.md).
- **Zero divides zero alone**: `Nat0.divides 0 0` is `true`, `Nat0.divides 0 7` is `false`.
- **A positive divisor divides when it leaves no remainder**: `Nat0.divisibility.remainder` states `Divides (+ d) n <-> n %. d = 0`.
- **No number is both even and odd**: `parity.exclusion` states `~ (Even n /\ Odd n)`, beside `parity.totality`, `Even n \/ Odd n`.
- **`Integer` asks `Nat0` about the magnitudes**, since neither divisibility nor parity sees the sign: `Integer.divisibility.magnitude` states `Divides d n <-> Nat0.Divides (abs d) (abs n)`, and `Integer.parity.even.magnitude` and `Integer.parity.odd.magnitude` state the same for `Even` and `Odd`; `Integer.Coprime a b` is `Nat0.gcd (abs a) (abs b) = 1`.

---

## Primes

`Nat0` has primes and composites, each a proposition with a `Bool` test, as above.

| Proposition | Test | Law | Example |
|:---|:---|:---|:---|
| `Prime p`: `1 < p` and every divisor is `1` or `p` | `test.prime p` | `primality.reflection` | `Nat0.test.prime 13` is `true` |
| `Composite n`: some divisor `d` with `1 < d < n` | `test.composite n` | `compositeness.reflection` | `Nat0.test.composite 9` is `true` |

- **The tests divide by trial.** `Nat0.trial n d` asks whether one of `2` to `d + 1` divides `n`, and `Nat0.trial.specification` states it; `test.prime` and `test.composite` try every number from `2` to one below `n`. `0` and `1` are neither prime nor composite.
- **A divisor of a positive number is no larger than it**: `Nat0.divisibility.bound` states `Divides d (+ n) -> d <= + n`, which is why trying up to `n - 1` is enough.
- **Above one, every number is one or the other**: `Nat0.primality.dichotomy` states `1 < n -> Prime n \/ Composite n`.
- **Two is the one even prime**: `Nat0.primality.parity` states `Prime p -> Even p -> p = 2`.
- **A prime shares nothing with what it does not divide**: `Nat0.primality.coprimality` states `Prime p -> ~ Divides p n -> Coprime p n`.
- **Trial division is slow on these unary numbers**: checking `test.prime 997 = true` by reflexivity takes about two minutes, so the tests suit small numbers.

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

**They compute.** A `Nat.Fast` is `Unity` with bits appended at the low end, `b :: 0` for a 0 and `b :: 1` for a 1 (the constructors `AppendZero` and `AppendOne`), written after `Import Nat.Fast.Bits.`, which `Nat` does not export, since there a list `x :: 1 :: l` would read `x :: 1` as a bit; `Nat0.Fast` adds zero, and `Bin.Signed` adds a sign. Their arithmetic works bit by bit, so `(10 ^ 11001000)%nat0_fast`, two to the power two hundred, reduces in the kernel at once, where a `Nat` that large could not even be written out.

**They are written in binary digits**: `1011%nat_fast`, `1011%nat0_fast` and `1011%b` are eleven, and `(-1011)%b` is minus eleven. A closed value prints the same way. Any other digit is refused, and so is a `Nat.Fast` literal opening with 0. The short key `%b` goes to `Bin.Signed` because only its literals can carry a sign.

**`Nat.Fast` and `Nat0.Fast` also read decimal digits**, under a key of their own: `2024%nat_fast_decimal` is the same term as `11111101000%nat_fast`, and `738944%nat0_fast_decimal` the same as `10110100011010000000%nat0_fast`. A `Nat.Fast` literal opening with 0 is refused here too. A closed value still prints in binary, unless the decimal scope is open.

**Division takes a `Nat.Fast` divisor, which is never zero:**

- `(1011 /. 11%nat_fast)%nat0_fast` is three, and `(1011 %. 11%nat_fast)%nat0_fast` is two;
- `Bin.Signed` divides the magnitude and keeps the sign, so `((-1011) /. 11%nat_fast)%b` is minus three, and it has no remainder, as `Integer` has none.

**`Nat.Fast.length b` is the number of bits of `b`**, its leading 1 included: `Nat.Fast.length 1011%nat_fast` is `100%nat_fast`, four. `Nat.Fast.length.boundedness` states `b < 10 ^ length b` and `10 ^ length b <= b :: 0`.

**`Nat0.Fast` also has:**

- `Nat0.Fast.gcd`, by Euclid's algorithm; a quotient or a gcd of two 64-bit numbers reduces in the kernel at once;
- `Nat0.Fast.test.prime`, by trial division up to the square root, which agrees with `Nat0.test.prime` (`Nat0.Fast.conversion.primality`);
- the bitwise `&&`, `||` and `^^`, with `shift.left`, `shift.right` and `test.bit`; `shift.right` is division by a power of two (`Nat0.shifting.right.quotient`);
- `Nat0.Fast.root.square n`, the integer square root of `n` and its remainder, two bits of `n` at a time: `Nat0.Fast.root.square 1010%nat0_fast` is the pair of `11` and `1`, three and one. `Nat0.Fast.radication.square.characterization` states that `u * u <= n` holds exactly when `u` is at most the root.

**Their laws are proved through the unary types.** `Nat.Fast.convert.into.nat`, `Nat0.Fast.convert.into.nat0` and `Bin.Signed.convert.into.integer` convert each to its counterpart, and a conversion law says what each operation becomes there (`Nat0.Fast.conversion.addition`, `Bin.Signed.conversion.difference`). The algebraic laws and instances are those of `Nat`, `Nat0` and `Integer`: `Bin.Signed` is a ring, and its addition an abelian group.

**A statement about `Nat.Fast`, `Nat0.Fast` or `Bin.Signed` is proved in `Nat`, `Nat0` or `Integer`.** The tactic `mutatis mutandis` moves it there ([the tactic language](tactic.md)), and the laws of `Nat`, `Nat0` and `Integer` finish it; a concrete value is computed on the binary type, where it stays small.

**`Integer`'s order meets its arithmetic**, and serves `Bin.Signed` through `mutatis mutandis`. The laws of `<` and `<=` against the operations:

- **addition:** `Integer.addition.order.strict.monotonicity` (`y < z -> x + y < x + z`), its `cancellation`, `Integer.addition.order.monotonicity` for `<=`, `Integer.addition.order.mixed.monotonicity` (`a <= c -> b < d -> a + b < c + d`) and `Integer.addition.order.accumulation` (both `<=`);
- **negation and subtraction:** `Integer.order.negation.strict.reversal` (`x < y <-> - y < - x`), `Integer.order.negation.reversal` for `<=`, and `Integer.order.subtraction.{left.monotonicity, right.antitonicity, positivity}`;
- **the successor:** `Integer.order.incrementation.{extensivity, specification, adjacency}`, `Integer.order.decrementation.extensivity` and `Integer.order.discreteness` (`x < y + 1 <-> x <= y`);
- **signs:** `Integer.order.sign.negativity` (`- p < 0`) and `Integer.order.sign.positivity` (`0 < + p`), and `Integer.order.embedding.{preservation, nonnegativity}` for a `Nat0` read as an `Integer`;
- **multiplication:** `Integer.multiplication.left.order.strict.{monotonicity, reversal}` (by a positive factor, by a negative one), `Integer.multiplication.left.order.monotonicity`, `Integer.multiplication.left.negation` and the signs of a product, `Integer.multiplication.sign.*`;
- **comparison, minimum and maximum:** `Integer.comparison.{translation, negation}`, `Integer.minimum.left.distributivity.addition`, `Integer.maximum.left.distributivity.addition` and `Integer.minimum.duality`;
- **differences of two `Nat0`:** `Integer.difference.nat0.{additivity, invariance, specification, right.identity, left.negation}`, the laws of `Integer.sub.nat0`, which `Bin.Signed.sub.nat0.fast` meets through `mutatis mutandis`.

**`Nat0`'s order meets its arithmetic** in the same way, with no sign to track, and serves `Nat0.Fast` through `mutatis mutandis`:

- **the least number:** `Nat0.order.bottom` (`0 <= n`);
- **addition:** `Nat0.addition.right.order.extensivity` (`n <= m + n`), `Nat0.addition.order.monotonicity` (`m <= n -> k + m <= k + n`), its `cancellation`, `Nat0.addition.order.strict.monotonicity` (`m < n -> k + m < k + n`) and `Nat0.addition.order.accumulation` (`a <= c -> b <= d -> a + b <= c + d`);
- **the successor:** `Nat0.order.succession` (`m < n -> m + 1 <= n`) and `Nat0.order.discreteness` (`m < n + 1 <-> m <= n`);
- **multiplication:** `Nat0.multiplication.left.order.strict.monotonicity` (by a positive factor) and `Nat0.multiplication.left.order.monotonicity`, which needs no premise on the factor;
- **division:** `Nat0.division.characterization` (`m * d <= n <-> m <= n /. d`);
- **positional numbers:** for a count `q` of units `k` and a rest `r < k`, `Nat0.order.positional.boundedness` (`q < b -> k * q + r < k * b`) and `Nat0.order.positional.monotonicity` (`q1 < q2 -> k * q1 + r1 < k * q2 + r2`, whatever `r2`).

---

## Rational.Fast

**A fraction on the binary numbers, always in lowest terms.** `Rational.Fast.introduction n d p` takes a `Bin.Signed` numerator `n`, a `Nat.Fast` denominator `d`, never zero by its type, and a proof `p` of `Assert (Nat0.Fast.coprime (Bin.Signed.abs n) (Nat0.Fast.Positive d))`: the two share no divisor but one. `Rational.Fast.make n d` divides both by their greatest common divisor, and on a closed value its proof computes to `I`, so `make 2 4` and `make 1 2` are one term and `Identity.reflexivity` compares them.

**It is written in decimal digits**, under its one key: `1.5%q_fast`, `(-0.25)%q_fast`, `7%q_fast`, and `15e-1%q_fast` with an exponent of ten, each read exactly; hexadecimal is refused. A closed value whose denominator has no prime factor but 2 and 5 prints back as a decimal, `(0.5 + 0.25)%q_fast` as `0.75%q_fast`; any other, such as a third, prints as its term.

**`Rational.Fast.convert.from.scientific m e` is `m` times ten to the `e`**, exactly, for the two `Bin.Signed` a `Json.Number` holds: `Rational.Fast.convert.from.scientific 1111%b (-1)%b` is `1.5%q_fast`. `Rational.Fast.convert.from.bin.signed` embeds an integer, and `Rational.Fast.convert.into.bin.signed` gives it back, `None` unless the denominator is one.

**Its arithmetic and order are those of `Rational`**: `negate`, `add`, `sub` and `mul`, written `-`, `+` and `*` under `%q_fast`, `inverse`, which answers `None` at zero, `compare`, `<` and `<=`, and the tests `equal_to`, `less_than`, `min` and `max` of `Ordered`.

**Its laws are `Rational`'s, through `mutatis mutandis`.** `Rational.Fast.convert.into.rational` converts a value, and a conversion law per operation, registered with the tactic, says what the operation becomes in `Rational` (`Rational.Fast.conversion.addition`, `Rational.Fast.conversion.making`, `Rational.Fast.conversion.zero`). The instances are those of `Rational`: `Rational_Fast_ordered`, and `Rational_Fast_ring` with the monoids and groups beneath it.
