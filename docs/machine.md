<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Machine units

`JW.Coding` holds the units of fixed width, and the byte order of the wider ones, under `Coding/Machine/`:

| Type | What it is | Literals |
|:---|:---|:---|
| `Bit` | One binary digit | `0%bit`, `1%bit` |
| `Byte` | Eight bits, the most significant first | Hexadecimal only: `0xFF%byte` |
| `Endian` | The order a word lays its bytes out in: `Endian.Little` or `Endian.Big` | -- |
| `Word.W16` | A half word: 16 bits, two bytes | Hexadecimal only: `0x1234%w16` |
| `Word.W32` | A word: 32 bits, four bytes | Hexadecimal only: `0x12345678%w32` |
| `Word.W64` | A double word: 64 bits, eight bytes | Hexadecimal only: `0x0123456789ABCDEF%w64` |
| `Word.W128` | A quad word: 128 bits, sixteen bytes | Hexadecimal only, up to 32 digits: `0xFF%w128` |
| `U8` | A byte read as a number from 0 to 255 (2^8 - 1) | Decimal or hexadecimal: `200%u8`, `0xFF%u8` |
| `I8` | A byte read in two's complement, from -128 (-2^7) to 127 (2^7 - 1) | Decimal or hexadecimal, with a sign: `100%i8`, `(-100)%i8`, `0x7F%i8` |
| `U16` | Two bytes read as a number from 0 to 65535 (2^16 - 1) | Decimal or hexadecimal: `60000%u16`, `0xFFFF%u16` |
| `I16` | Two bytes read in two's complement, from -32768 (-2^15) to 32767 (2^15 - 1) | Decimal or hexadecimal, with a sign: `(-30000)%i16`, `0x7FFF%i16` |
| `U32` | Four bytes read as a number from 0 to 4294967295 (2^32 - 1) | Decimal or hexadecimal: `4000000000%u32`, `0xFFFFFFFF%u32` |
| `I32` | Four bytes read in two's complement, from -2147483648 (-2^31) to 2147483647 (2^31 - 1) | Decimal or hexadecimal, with a sign: `(-2000000000)%i32`, `0x7FFFFFFF%i32` |
| `U64` | Eight bytes read as a number from 0 to 18446744073709551615 (2^64 - 1) | Decimal or hexadecimal: `10000000000000000000%u64`, `0xFFFFFFFFFFFFFFFF%u64` |
| `I64` | Eight bytes read in two's complement, from -9223372036854775808 (-2^63) to 9223372036854775807 (2^63 - 1) | Decimal or hexadecimal, with a sign: `(-1000000000000)%i64`, `0x7FFFFFFFFFFFFFFF%i64` |

A literal too wide for its type is refused when the file is compiled, whatever its length. A closed value prints back as a literal: a byte or a word in hexadecimal, a fixed-width integer in decimal.

---

## Bits and bytes

- **A bit is a datum, not a truth value.** `Bit` and `Bool` are separate types, crossed by `Bit.convert.from.bool` and `Bit.convert.into.bool`.
- **The bitwise operations carry a dot**, `~.`, `&.`, `|.` and `^.`, apart from `Bool`'s `!`, `&&`, `||` and `^^`. They group as in C, `~.` tightest, then `&.`, `^.` and `|.`, so `(~. x &. y |. z)%byte` is `((~. x) &. y) |. z`.
- **A `Byte` shifts and rotates** by a `Nat0` count, and a rotation by eight places gives the byte back (`Byte.rotation.left.period`).
- **A `Byte` has no arithmetic.** Reading bytes as a number is what the fixed-width integers do.

---

## Words

`Word.W16`, `Word.W32`, `Word.W64` and `Word.W128` hold 16, 32, 64 and 128 bits, named by their width. Each is built from `Byte`s directly and depends on no other word. Like a `Byte`, a word is bits and has no arithmetic.

- **An architecture's own names are aliases.** How wide a "word" is depends on the architecture, so `Word.ARM`, `Word.X86`, `Word.MIPS` and `Word.RISCV` give each width the name that architecture uses. Each name is the width module itself, not a copy: `Word.ARM.W.T` is `Word.W32.T`, and `Word.X86.D.and` is `Word.ARM.W.and`.

| Width | `Word.ARM` | `Word.X86` | `Word.MIPS` | `Word.RISCV` |
|:---|:---|:---|:---|:---|
| `Word.W16` | `H`, halfword | `W`, word | `H`, halfword | `H`, halfword |
| `Word.W32` | `W`, word | `D`, doubleword | `W`, word | `W`, word |
| `Word.W64` | `D`, doubleword | `Q`, quadword | `D`, doubleword | `D`, doubleword |
| `Word.W128` | `Q`, quadword | -- | -- | `Q`, quadword |

- **The names follow each architecture's manual.** MIPS defines a halfword of 16 bits, a word of 32 and a doubleword of 64, and no quadword (MIPS64 Architecture For Programmers, Volume I, section 2.8.1). RISC-V defines a word of 32 bits, a halfword of 16, a doubleword of 64 and a quadword of 128 (the RISC-V Unprivileged ISA, introduction, "Memory").

- **A word carries its byte order.** Its first field is an `Endian`, and its bytes follow in the order that tag names: `0x1234%w16` is `Word.W16.introduction Endian.Little 0x34 0x12`, and `0x1234%w16_big` is `Word.W16.introduction Endian.Big 0x12 0x34`.
- **Little-endian is the default.** The plain key `%w16` reads a literal little-endian, and `%w16_little` and `%w16_big` name the order outright. A closed word prints in hexadecimal with every digit, under the plain key when it is little-endian and under `_big` when it is not: `0x00ff%w16`, `0x00ff%w16_big`. The other words have the same three keys: `%w32`, `%w64`, `%w128`, each with `_little` and `_big`.
- **The bytes are read by significance, whatever the order.** `Word.W16.low` and `Word.W16.high` give the least and the most significant byte, and `Word.W32.byte0` to `Word.W32.byte3` the bytes from the least significant up, as far as `Word.W128.byte15`. `make e` takes the bytes in the same order and lays them out as `e` names.
- **`with_endian e x` lays the value of `x` out in the order `e`**, and `Zero e` is the zero word laid out in that order.
- **Operands of different orders are converted, then combined.** `~.`, `&.`, `|.` and `^.` act on the value, and the result takes the order of the left operand (`Word.W16.conjunction.endian.conversion`): `(0x00FF &. 0x0F0F%w16_big)%w16` is `0x000F%w16`.
- **A forced version fixes the order of the result.** `and_little_endian` and `and_big_endian` convert both operands to the order they name before combining them, and `flip`, `or` and `xor` have the same pair: `Word.W16.and_big_endian 0x00FF 0x0F0F` is `0x000F%w16_big`.
- **Shifts and rotations count by significance**, a `Nat0` number of places, whatever the order: `Word.W16.shift_left 0x0080 1%n0` is `0x0100%w16`, and `0x0080%w16_big` shifts to `0x0100%w16_big`. A rotation by the full width gives the word back (`Word.W16.rotation.left.period`).
- **`convert.into.bytes` lists the bytes as they are laid out**, and `convert.from.bytes e` reads such a list back as a word of order `e`, or `None` when its length is wrong: `Word.W16.convert.into.bytes 0x1234` lists `0x34` then `0x12`, and `Word.W16.convert.into.bytes 0x1234%w16_big` lists `0x12` then `0x34`.
- **Every law holds in either order, commutativity excepted.** Associativity, identity, distributivity and the rotation laws are stated for any word; `x &. y = y &. x` is stated only for two words of one order (`Word.W16.conjunction.endian.little.commutativity`, `Word.W16.conjunction.endian.big.commutativity`), since the result takes the left operand's order. For that reason, and because the identity `Zero (endian x)` depends on the operand, no word type has an instance of the algebraic classes.

---

## Fixed-width integers

The fixed-width integers come in pairs, one per width: `U8` and `I8` hold one byte, `U16` and `I16` two, `U32` and `I32` four, `U64` and `I64` eight, the most significant byte first. Every width is built the same way, so what this page says of `U8` holds of `U16`, `U32` and `U64` with the width changed, and what it says of `I8` holds of the other signed types.

- **The values compute in binary.** An unsigned value is read as a `Bin0` (`U8.convert.into.b0`), a signed one as a `SignedBin` (`I8.convert.into.b_signed`), and `compare`, the literals and the printing all go through that value, so 64-bit arithmetic computes at once where a unary `Nat0` would build the value one successor at a time.
- **Each type names its modulus.** `U8.modulus` is 256 (2^8) as a `Bin`, `U64.modulus` is 2^64, and the laws are stated with it.
- **Each width proves its bit-level laws itself, and shares the rest.** `I8` wraps a `Byte` of its own and imports nothing of `U8`, and no width imports a narrower one; the laws that follow from the bit-level ones are proved once for every width, as [Shared laws](#shared-laws) describes.

---

## Unsigned integers

`U8`'s `+`, `-` and `*` wrap modulo `U8.modulus`, the `-` both the infix subtraction and the prefix two's complement: `(200 + 100)%u8` is `44`, and `(3 - 5)%u8` is `254`.

- **Subtraction has the laws of the other number types.** `U8.subtraction.specification` states `x - y = x + (- y)`, beside `subtraction.inversion.addition`, `addition.inversion.subtraction` and `subtraction.right.identity`; every width, signed or not, has the same four. `x - x = 0` follows from `subtraction.specification` and the right half of `addition.inverse`.

- **The carry and the borrow are returned.** `U8.add_with_carry` and `U8.sub_with_borrow` ripple a carry or a borrow through every place and return it with the result.
- **Every operation is stated against the value.** `U8.conversion.addition` is `convert.into.b0 (x + y)%u8 = (x + y) %. modulus` in `Bin0`, the right side adding the values without wrapping, and `U8.conversion.left.shift` makes a shift to the left a multiplication by a power of two.
- **Division and remainder return an `Option`.** `x /. y` and `x %. y` divide through `Bin0`, and give `None` when `y` is `0`: `(200 /. 7)%u8` is `Some 28` and `(200 %. 7)%u8` is `Some 4`. The quotient is never more than `x`, so it never wraps: `U8.conversion.division` makes its value the `Bin0` quotient, and `U8.conversion.modulo` does the same for the remainder.
- **The arithmetic is a ring.** `+` and `*` form one, `U8.convert.from.b0`, `U8.convert.from.b_signed` and `U8.convert.from.nat0` read a number modulo `U8.modulus` (`U8.convert.from.b_signed (-1)` is `255`), `U8.convert.into.b_signed` gives the value as a `SignedBin`, and `U8.compare` orders by value.
- **A negative literal is refused.** Under `%u8` and the other unsigned keys, `- 1` is read as a negative literal and refused; the negation of a literal is written `- U8.One` or `U8.negate 1`.
- **The bounds are `U8.Zero` and `U8.Max`.** `U8.Max` is 255, every bit set; `U8.bound.lower` and `U8.bound.upper` put every value between the two, and `U8.bound.range` states the upper one for the value in `Bin0`.
- **Each flag says when the result is exact.** `U8.overflow.addition.specification` makes the carry of `add_with_carry 0 x y` clear exactly when the sum of the values is below the modulus, and `U8.overflow.subtraction.specification` makes the borrow of `sub_with_borrow 0 x y` clear exactly when `y <= x`: `U8.add_with_carry 0 200 100` is `(1, 44)`, and `U8.sub_with_borrow 0 3 5` is `(1, 254)`. A clear flag makes the result exact (`overflow.addition.exactness`, `overflow.subtraction.exactness`) and keeps the order (`overflow.addition.monotonicity`).
- **Multiplication returns its flag too.** `U8.mul_with_overflow` returns the wrapped product with a flag, set when the product of the values is not below the modulus, so when the high half of the full product is not zero: `U8.mul_with_overflow 16 16` is `(1, 0)`, and `U8.mul_with_overflow 15 17` is `(0, 255)`. `U8.overflow.multiplication` states the flag, the exact product under a clear flag, and the order under a positive factor.
- **The successor stays in range away from the bounds.** `U8.increment.exactness` makes the value of `x + U8.One` one more than that of `x` for every `x` but `U8.Max`, and `U8.decrement.exactness` does the same for `x - U8.One` and every `x` but `U8.Zero`.

---

## Signed integers

`I8`'s `+`, `-` and `*` wrap modulo `I8.modulus` as well: `(127 + 1)%i8` is `-128`, and so is `(- (-128))%i8`, while `(3 - 5)%i8` is `-2`.

- **Every operation is stated against the signed value.** The laws go through `I8.unsigned_value`, which reads the same bits as an unsigned number from 0 to 255 (its laws are the `I8.reinterpretation` ones, the bits being reinterpreted), and from it `I8.convert.into.b_signed` takes the signed value.
- **The overflow is a flag.** `I8.add_with_overflow` returns the sum with a flag, set when the operands share a sign that the sum does not; `I8.conversion.addition` makes `convert.into.b_signed (x + y)` the sum `convert.into.b_signed x + convert.into.b_signed y` in `SignedBin` whenever that flag is clear.
- **The right shift is arithmetic.** `I8.shift_right` copies the sign bit, so a shift by one place halves the value rounding down (`I8.conversion.right.halving`), and `I8.shift_right (-1) 3` is still `-1`.
- **The arithmetic is a ring.** `+` and `*` form one, `I8.convert.from.b_signed` and `I8.convert.from.integer` read a number modulo `I8.modulus`, and `I8.compare` orders by the signed value, `-1` before `1`.
- **A value in range comes back.** `I8.conversion.retraction.nonnegative` and `I8.conversion.retraction.negative` make `convert.into.b_signed (convert.from.b_signed z)` equal to `z` for every `z` from -128 to 127, and `I8.conversion.boundedness` puts `convert.into.b_signed x` in that range.
- **Division rounds toward zero and returns an `Option`.** `x /. y` divides through `SignedBin`, and gives `None` when `y` is `0`: `((-7) /. 2)%i8` and `(7 /. (-2))%i8` are both `Some (-3)`. Its one overflow, `(-128) /. (-1)`, wraps to `-128`. `I8.conversion.division.positive` and `I8.conversion.division.negative` make the quotient's value the `SignedBin` quotient, the second in every case but that one.
- **There is no signed remainder.** The remainder that goes with `/.` takes the sign of `x`: it is the remainder of the magnitudes, `(SignedBin.abs x %. d)%b0` for a divisor of magnitude `d`, negated when `x` is negative.
- **The bounds are `I8.Min` and `I8.Max`.** `I8.Min` is -128 and `I8.Max` is 127; `I8.bound.lower` and `I8.bound.upper` put every value between the two, and `I8.bound.range` states both for the signed value in `SignedBin`. `I8.negation.minimum` is `- I8.Min = I8.Min`, and `I8.negation.exactness` makes `convert.into.b_signed (- x)` the negation of `convert.into.b_signed x` for every other `x`.
- **Each flag says when the result is exact.** `I8.add_with_overflow`, `I8.sub_with_overflow` and `I8.mul_with_overflow` return the wrapped result with a flag, and `I8.overflow.addition.specification`, `I8.overflow.subtraction.specification` and `I8.overflow.multiplication.specification` make the flag clear exactly when the result in `SignedBin` lies from -128 to 127: `I8.sub_with_overflow (-128) 1` is `(1, 127)`, `I8.mul_with_overflow 16 8` is `(1, -128)`, and `I8.mul_with_overflow (-16) 8` is `(0, -128)`. A clear flag makes the result exact, and keeps the order, the product under a positive factor.
- **The wrapping is stated in `SignedBin`.** `I8.wrapping.additivity`, `I8.wrapping.negation` and `I8.wrapping.multiplicativity` make `convert.from.b_signed` turn `SignedBin`'s `+`, `-` and `*` into `I8`'s, and `I8.wrapping.upper` and `I8.wrapping.lower` give the value of a sum past one end by less than the modulus.
- **The successor stays in range away from the bounds.** `I8.increment.exactness` makes `convert.into.b_signed (x + I8.One)` one more than `convert.into.b_signed x` for every `x` but `I8.Max`, and `I8.decrement.exactness` does the same for `x - I8.One` and every `x` but `I8.Min`.

---

## Shared laws

The laws that follow from a width's bit-level laws are proved once, in a functor, and each width includes them. The width's file binds its own operations and laws to the functor's parameter in a module, and an `Include` places the functor's laws in the width's module, stated with the width's own operations: `U8.addition.associativity` reads `U8.add`, so `leibniz` rewrites with it.

| Functor | Binding module | Topics it gives | What the width supplies |
|---|---|---|---|
| `Modular.Laws` | `Residue` | `addition`, `subtraction`, `multiplication` | the value below the modulus and its `conversion` laws (`U8.conversion.*`, `I8.reinterpretation.*`) |
| `Unsigned.Laws` | `Width` | `bound`, `overflow`, `increment`, `decrement`, `order`, `comparison` | the carry and borrow equations, `Max`, `compare` |
| `Signed.Laws` | `Width` | `bound`, `sign`, `wrapping`, `overflow`, `negation`, `increment`, `decrement`, `order`, `comparison` | the signed value and its retractions, the flags, `Min`, `Max`, `compare` |

- **`Modular.Laws` comes first.** Each width includes it right after its value laws, since the later laws of the file use the ring laws; `Unsigned.Laws` or `Signed.Laws` comes at the end, followed by the `Ordered` instance.
- **A field is not an axiom.** Every `Parameter` of a module type is a field that each width defines or proves, and `Print Assumptions` of an included law is closed.

---

## Conversions

- **The two types of a width meet at its bytes**: `convert.into.byte` and `convert.from.byte` at 8 bits, `convert.into.w16 e` and `convert.from.w16` at 16, `convert.into.w32 e` and `convert.from.w32` at 32, `convert.into.w64 e` and `convert.from.w64` at 64, the word laid out in the order `e` names. `I8.convert.from.byte (U8.convert.into.byte 255)` is `-1`, and so is `I64.convert.from.w64 (U64.convert.into.w64 Endian.Big 18446744073709551615)`.
- **Any two types meet through the binary value.** `convert.from.b0` and `convert.from.b_signed` read a value modulo the target's modulus, and the coercions below supply it: `U16.convert.from.b0 x` keeps the low 16 bits of an `x : U32`, `U64.convert.from.b0` zero-extends it, `I64.convert.from.b_signed` sign-extends an `I8`, and `I32.convert.from.b0` and `U32.convert.from.b_signed` read the same 32 bits as the other type: `I32.convert.from.b0 4294967295%u32` is `-1`, and `U32.convert.from.b_signed (-1)%i32` is `4294967295`.
- **Every fixed-width integer widens without being written**, as the number types do: an unsigned value stands wherever a `Bin0` or a `Nat0` is expected, a signed one wherever a `SignedBin` or an `Integer` is. Each conversion is printed in the goal.
- **The unary conversions are for stating and proving.** `U8.convert.into.nat0` and `I8.convert.into.integer` go through the binary value; computing is done in `Bin0` or `SignedBin`.
- **The operators are then the numbers' own**: `(x + y)%b0` or `(x + y)%n0`, with `x` and `y` of type `U8`, adds their values without wrapping, where `(x + y)%u8` wraps.
