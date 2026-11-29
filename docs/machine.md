<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Machine units

`JW.Data` holds the units of fixed width, and the byte order of the wider ones, under `Data/Machine/`:

| Type | What it is | Literals |
|:---|:---|:---|
| `Bit` | One binary digit | `0%bit`, `1%bit` |
| `Byte` | Eight bits, the most significant first | Hexadecimal only: `0xFF%byte` |
| `Endian` | The order a word lays its bytes out in: `Endian.Little` or `Endian.Big` | -- |
| `HWord` | A half word: 16 bits, two bytes | Hexadecimal only: `0x1234%hword` |
| `Word` | A word: 32 bits, four bytes | Hexadecimal only: `0x12345678%word` |
| `DWord` | A double word: 64 bits, eight bytes | Hexadecimal only: `0x0123456789ABCDEF%dword` |
| `QWord` | A quad word: 128 bits, sixteen bytes | Hexadecimal only, up to 32 digits: `0xFF%qword` |
| `UInt8` | A byte read as a number from 0 to 255 (2^8 - 1) | Decimal or hexadecimal: `200%uint8`, `0xFF%uint8` |
| `Int8` | A byte read in two's complement, from -128 (-2^7) to 127 (2^7 - 1) | Decimal or hexadecimal, with a sign: `100%int8`, `(-100)%int8`, `0x7F%int8` |
| `UInt16` | Two bytes read as a number from 0 to 65535 (2^16 - 1) | Decimal or hexadecimal: `60000%uint16`, `0xFFFF%uint16` |
| `Int16` | Two bytes read in two's complement, from -32768 (-2^15) to 32767 (2^15 - 1) | Decimal or hexadecimal, with a sign: `(-30000)%int16`, `0x7FFF%int16` |
| `UInt32` | Four bytes read as a number from 0 to 4294967295 (2^32 - 1) | Decimal or hexadecimal: `4000000000%uint32`, `0xFFFFFFFF%uint32` |
| `Int32` | Four bytes read in two's complement, from -2147483648 (-2^31) to 2147483647 (2^31 - 1) | Decimal or hexadecimal, with a sign: `(-2000000000)%int32`, `0x7FFFFFFF%int32` |
| `UInt64` | Eight bytes read as a number from 0 to 18446744073709551615 (2^64 - 1) | Decimal or hexadecimal: `10000000000000000000%uint64`, `0xFFFFFFFFFFFFFFFF%uint64` |
| `Int64` | Eight bytes read in two's complement, from -9223372036854775808 (-2^63) to 9223372036854775807 (2^63 - 1) | Decimal or hexadecimal, with a sign: `(-1000000000000)%int64`, `0x7FFFFFFFFFFFFFFF%int64` |

A literal too wide for its type is refused when the file is compiled, whatever its length. A closed value prints back as a literal: a byte or a word in hexadecimal, a fixed-width integer in decimal.

---

## Bits and bytes

- **A bit is a datum, not a truth value.** `Bit` and `Bool` are separate types, crossed by `Bit.convert.from.bool` and `Bit.convert.into.bool`.
- **The bitwise operations carry a dot**, `~.`, `&.`, `|.` and `^.`, apart from `Bool`'s `!`, `&&`, `||` and `^^`. They group as in C, `~.` tightest, then `&.`, `^.` and `|.`, so `(~. x &. y |. z)%byte` is `((~. x) &. y) |. z`.
- **A `Byte` shifts and rotates** by a `Nat0` count, and a rotation by eight places gives the byte back (`Byte.rotation.left.period`).
- **A `Byte` has no arithmetic.** Reading bytes as a number is what the fixed-width integers do.

---

## Words

`HWord`, `Word`, `DWord` and `QWord` hold 16, 32, 64 and 128 bits, the half word, word, double word and quad word of ARM and RISC-V; x86 names them differently, its word being 16 bits and its doubleword 32. Each is built from `Byte`s directly and depends on no other word. Like a `Byte`, a word is bits and has no arithmetic.

- **A word carries its byte order.** Its first field is an `Endian`, and its bytes follow in the order that tag names: `0x1234%hword` is `HWord.introduction Endian.Little 0x34 0x12`, and `0x1234%hword_big` is `HWord.introduction Endian.Big 0x12 0x34`.
- **Little-endian is the default.** The plain key `%hword` reads a literal little-endian, and `%hword_little` and `%hword_big` name the order outright. A closed word prints in hexadecimal with every digit, under the plain key when it is little-endian and under `_big` when it is not: `0x00ff%hword`, `0x00ff%hword_big`. The other words have the same three keys: `%word`, `%dword`, `%qword`, each with `_little` and `_big`.
- **The bytes are read by significance, whatever the order.** `HWord.low` and `HWord.high` give the least and the most significant byte, and `Word.byte0` to `Word.byte3` the bytes from the least significant up, as far as `QWord.byte15`. `make e` takes the bytes in the same order and lays them out as `e` names.
- **`with_endian e x` lays the value of `x` out in the order `e`**, and `Zero e` is the zero word laid out in that order.
- **Operands of different orders are converted, then combined.** `~.`, `&.`, `|.` and `^.` act on the value, and the result takes the order of the left operand (`HWord.conjunction.endian.conversion`): `(0x00FF &. 0x0F0F%hword_big)%hword` is `0x000F%hword`.
- **A forced version fixes the order of the result.** `and_little_endian` and `and_big_endian` convert both operands to the order they name before combining them, and `flip`, `or` and `xor` have the same pair: `HWord.and_big_endian 0x00FF 0x0F0F` is `0x000F%hword_big`.
- **Shifts and rotations count by significance**, a `Nat0` number of places, whatever the order: `HWord.shift_left 0x0080 1%n0` is `0x0100%hword`, and `0x0080%hword_big` shifts to `0x0100%hword_big`. A rotation by the full width gives the word back (`HWord.rotation.left.period`).
- **`convert.into.bytes` lists the bytes as they are laid out**, and `convert.from.bytes e` reads such a list back as a word of order `e`, or `None` when its length is wrong: `HWord.convert.into.bytes 0x1234` lists `0x34` then `0x12`, and `HWord.convert.into.bytes 0x1234%hword_big` lists `0x12` then `0x34`.
- **Every law holds in either order, commutativity excepted.** Associativity, identity, distributivity and the rotation laws are stated for any word; `x &. y = y &. x` is stated only for two words of one order (`HWord.conjunction.endian.little.commutativity`, `HWord.conjunction.endian.big.commutativity`), since the result takes the left operand's order. For that reason, and because the identity `Zero (endian x)` depends on the operand, no word type has an instance of the algebraic classes.

---

## Fixed-width integers

The fixed-width integers come in pairs, one per width: `UInt8` and `Int8` hold one byte, `UInt16` and `Int16` two, `UInt32` and `Int32` four, `UInt64` and `Int64` eight, the most significant byte first. Every width is built the same way, so what this page says of `UInt8` holds of `UInt16`, `UInt32` and `UInt64` with the width changed, and what it says of `Int8` holds of the other signed types.

- **The values compute in binary.** An unsigned value is read as a `Bin0` (`UInt8.convert.into.b0`), a signed one as a `SignedBin` (`Int8.convert.into.b_signed`), and `compare`, the literals and the printing all go through that value, so 64-bit arithmetic computes at once where a unary `Nat0` would build the value one successor at a time.
- **Each type names its modulus.** `UInt8.modulus` is 256 (2^8) as a `Bin`, `UInt64.modulus` is 2^64, and the laws are stated with it.
- **Each width proves its bit-level laws itself, and shares the rest.** `Int8` wraps a `Byte` of its own and imports nothing of `UInt8`, and no width imports a narrower one; the laws that follow from the bit-level ones are proved once for every width, as [Shared laws](#shared-laws) describes.

---

## Unsigned integers

`UInt8`'s `+`, `-` and `*` wrap modulo `UInt8.modulus`, the `-` both the infix subtraction and the prefix two's complement: `(200 + 100)%uint8` is `44`, and `(3 - 5)%uint8` is `254`.

- **Subtraction has the laws of the other number types.** `UInt8.subtraction.specification` states `x - y = x + (- y)`, beside `subtraction.inversion.addition`, `addition.inversion.subtraction`, `subtraction.right.identity` and `subtraction.annihilation`; every width, signed or not, has the same five.

- **The carry and the borrow are returned.** `UInt8.add_with_carry` and `UInt8.sub_with_borrow` ripple a carry or a borrow through every place and return it with the result.
- **Every operation is stated against the value.** `UInt8.conversion.addition` is `convert.into.b0 (x + y)%uint8 = (x + y) %. modulus` in `Bin0`, the right side adding the values without wrapping, and `UInt8.conversion.left.shift` makes a shift to the left a multiplication by a power of two.
- **Division and remainder return an `Option`.** `x /. y` and `x %. y` divide through `Bin0`, and give `None` when `y` is `0`: `(200 /. 7)%uint8` is `Some 28` and `(200 %. 7)%uint8` is `Some 4`. The quotient is never more than `x`, so it never wraps: `UInt8.conversion.division` makes its value the `Bin0` quotient, and `UInt8.conversion.modulo` does the same for the remainder.
- **The arithmetic is a ring.** `+` and `*` form one, `UInt8.convert.from.b0`, `UInt8.convert.from.b_signed` and `UInt8.convert.from.nat0` read a number modulo `UInt8.modulus` (`UInt8.convert.from.b_signed (-1)` is `255`), `UInt8.convert.into.b_signed` gives the value as a `SignedBin`, and `UInt8.compare` orders by value.
- **A negative literal is refused.** Under `%uint8` and the other unsigned keys, `- 1` is read as a negative literal and refused; the negation of a literal is written `- UInt8.One` or `UInt8.negate 1`.
- **The bounds are `UInt8.Zero` and `UInt8.Max`.** `UInt8.Max` is 255, every bit set; `UInt8.bound.lower` and `UInt8.bound.upper` put every value between the two, and `UInt8.bound.range` states the upper one for the value in `Bin0`.
- **Each flag says when the result is exact.** `UInt8.overflow.addition.specification` makes the carry of `add_with_carry 0 x y` clear exactly when the sum of the values is below the modulus, and `UInt8.overflow.subtraction.specification` makes the borrow of `sub_with_borrow 0 x y` clear exactly when `y <= x`: `UInt8.add_with_carry 0 200 100` is `(1, 44)`, and `UInt8.sub_with_borrow 0 3 5` is `(1, 254)`. A clear flag makes the result exact (`overflow.addition.exactness`, `overflow.subtraction.exactness`) and keeps the order (`overflow.addition.monotonicity`).
- **Multiplication returns its flag too.** `UInt8.mul_with_overflow` returns the wrapped product with a flag, set when the product of the values is not below the modulus, so when the high half of the full product is not zero: `UInt8.mul_with_overflow 16 16` is `(1, 0)`, and `UInt8.mul_with_overflow 15 17` is `(0, 255)`. `UInt8.overflow.multiplication` states the flag, the exact product under a clear flag, and the order under a positive factor.
- **The successor stays in range away from the bounds.** `UInt8.increment.exactness` makes the value of `x + UInt8.One` one more than that of `x` for every `x` but `UInt8.Max`, and `UInt8.decrement.exactness` does the same for `x - UInt8.One` and every `x` but `UInt8.Zero`.

---

## Signed integers

`Int8`'s `+`, `-` and `*` wrap modulo `Int8.modulus` as well: `(127 + 1)%int8` is `-128`, and so is `(- (-128))%int8`, while `(3 - 5)%int8` is `-2`.

- **Every operation is stated against the signed value.** The laws go through `Int8.unsigned_value`, which reads the same bits as an unsigned number from 0 to 255 (its laws are the `Int8.reinterpretation` ones, the bits being reinterpreted), and from it `Int8.convert.into.b_signed` takes the signed value.
- **The overflow is a flag.** `Int8.add_with_overflow` returns the sum with a flag, set when the operands share a sign that the sum does not; `Int8.conversion.addition` makes `convert.into.b_signed (x + y)` the sum `convert.into.b_signed x + convert.into.b_signed y` in `SignedBin` whenever that flag is clear.
- **The right shift is arithmetic.** `Int8.shift_right` copies the sign bit, so a shift by one place halves the value rounding down (`Int8.conversion.right.halving`), and `Int8.shift_right (-1) 3` is still `-1`.
- **The arithmetic is a ring.** `+` and `*` form one, `Int8.convert.from.b_signed` and `Int8.convert.from.integer` read a number modulo `Int8.modulus`, and `Int8.compare` orders by the signed value, `-1` before `1`.
- **A value in range comes back.** `Int8.conversion.retraction.nonnegative` and `Int8.conversion.retraction.negative` make `convert.into.b_signed (convert.from.b_signed z)` equal to `z` for every `z` from -128 to 127, and `Int8.conversion.boundedness` puts `convert.into.b_signed x` in that range.
- **Division rounds toward zero and returns an `Option`.** `x /. y` divides through `SignedBin`, and gives `None` when `y` is `0`: `((-7) /. 2)%int8` and `(7 /. (-2))%int8` are both `Some (-3)`. Its one overflow, `(-128) /. (-1)`, wraps to `-128`. `Int8.conversion.division.positive` and `Int8.conversion.division.negative` make the quotient's value the `SignedBin` quotient, the second in every case but that one.
- **There is no signed remainder.** The remainder that goes with `/.` takes the sign of `x`: it is the remainder of the magnitudes, `(SignedBin.abs x %. d)%b0` for a divisor of magnitude `d`, negated when `x` is negative.
- **The bounds are `Int8.Min` and `Int8.Max`.** `Int8.Min` is -128 and `Int8.Max` is 127; `Int8.bound.lower` and `Int8.bound.upper` put every value between the two, and `Int8.bound.range` states both for the signed value in `SignedBin`. `Int8.negation.minimum` is `- Int8.Min = Int8.Min`, and `Int8.negation.exactness` makes `convert.into.b_signed (- x)` the negation of `convert.into.b_signed x` for every other `x`.
- **Each flag says when the result is exact.** `Int8.add_with_overflow`, `Int8.sub_with_overflow` and `Int8.mul_with_overflow` return the wrapped result with a flag, and `Int8.overflow.addition.specification`, `Int8.overflow.subtraction.specification` and `Int8.overflow.multiplication.specification` make the flag clear exactly when the result in `SignedBin` lies from -128 to 127: `Int8.sub_with_overflow (-128) 1` is `(1, 127)`, `Int8.mul_with_overflow 16 8` is `(1, -128)`, and `Int8.mul_with_overflow (-16) 8` is `(0, -128)`. A clear flag makes the result exact, and keeps the order, the product under a positive factor.
- **The wrapping is stated in `SignedBin`.** `Int8.wrapping.additivity`, `Int8.wrapping.negation` and `Int8.wrapping.multiplicativity` make `convert.from.b_signed` turn `SignedBin`'s `+`, `-` and `*` into `Int8`'s, and `Int8.wrapping.upper` and `Int8.wrapping.lower` give the value of a sum past one end by less than the modulus.
- **The successor stays in range away from the bounds.** `Int8.increment.exactness` makes `convert.into.b_signed (x + Int8.One)` one more than `convert.into.b_signed x` for every `x` but `Int8.Max`, and `Int8.decrement.exactness` does the same for `x - Int8.One` and every `x` but `Int8.Min`.

---

## Shared laws

The laws that follow from a width's bit-level laws are proved once, in a functor, and each width includes them. The width's file binds its own operations and laws to the functor's parameter in a module, and an `Include` places the functor's laws in the width's module, stated with the width's own operations: `UInt8.addition.associativity` reads `UInt8.add`, so `leibniz` rewrites with it.

| Functor | Binding module | Topics it gives | What the width supplies |
|---|---|---|---|
| `Modular.Laws` | `Residue` | `addition`, `subtraction`, `multiplication` | the value below the modulus and its `conversion` laws (`UInt8.conversion.*`, `Int8.reinterpretation.*`) |
| `Unsigned.Laws` | `Width` | `bound`, `overflow`, `increment`, `decrement`, `order`, `comparison` | the carry and borrow equations, `Max`, `compare` |
| `Signed.Laws` | `Width` | `bound`, `sign`, `wrapping`, `overflow`, `negation`, `increment`, `decrement`, `order`, `comparison` | the signed value and its retractions, the flags, `Min`, `Max`, `compare` |

- **`Modular.Laws` comes first.** Each width includes it right after its value laws, since the later laws of the file use the ring laws; `Unsigned.Laws` or `Signed.Laws` comes at the end, followed by the `Comparable` instance.
- **A field is not an axiom.** Every `Parameter` of a module type is a field that each width defines or proves, and `Print Assumptions` of an included law is closed.

---

## Conversions

- **The two types of a width meet at its bytes**: `convert.into.byte` and `convert.from.byte` at 8 bits, `convert.into.hword e` and `convert.from.hword` at 16, `convert.into.word e` and `convert.from.word` at 32, `convert.into.dword e` and `convert.from.dword` at 64, the word laid out in the order `e` names. `Int8.convert.from.byte (UInt8.convert.into.byte 255)` is `-1`, and so is `Int64.convert.from.dword (UInt64.convert.into.dword Endian.Big 18446744073709551615)`.
- **Any two types meet through the binary value.** `convert.from.b0` and `convert.from.b_signed` read a value modulo the target's modulus, and the coercions below supply it: `UInt16.convert.from.b0 x` keeps the low 16 bits of an `x : UInt32`, `UInt64.convert.from.b0` zero-extends it, `Int64.convert.from.b_signed` sign-extends an `Int8`, and `Int32.convert.from.b0` and `UInt32.convert.from.b_signed` read the same 32 bits as the other type: `Int32.convert.from.b0 4294967295%uint32` is `-1`, and `UInt32.convert.from.b_signed (-1)%int32` is `4294967295`.
- **Every fixed-width integer widens without being written**, as the number types do: an unsigned value stands wherever a `Bin0` or a `Nat0` is expected, a signed one wherever a `SignedBin` or an `Integer` is. Each conversion is printed in the goal.
- **The unary conversions are for stating and proving.** `UInt8.convert.into.nat0` and `Int8.convert.into.integer` go through the binary value; computing is done in `Bin0` or `SignedBin`.
- **The operators are then the numbers' own**: `(x + y)%b0` or `(x + y)%n0`, with `x` and `y` of type `UInt8`, adds their values without wrapping, where `(x + y)%uint8` wraps.
