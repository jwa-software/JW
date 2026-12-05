<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Machine units

`Principia.Coding` holds the units of fixed width, and the byte order of the wider ones, under `Coding/Machine/`:

| Type | What it is | Literals |
|:---|:---|:---|
| `Bit` | One binary digit | `0%bit`, `1%bit` |
| `Byte` | Eight bits, the most significant first | Hexadecimal only: `0xFF%byte` |
| `Endian` | The order a word's bytes take when it is laid out in memory: `Endian.Little` or `Endian.Big` | -- |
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
| `F32` | IEEE 754's binary32: a sign bit, 8 exponent bits and 23 trailing significand bits, held in a `U32` | None: read from the bits, `F32.convert.from.bits 0x3F800000%u32` is 1 |
| `F64` | IEEE 754's binary64: a sign bit, 11 exponent bits and 52 trailing significand bits, held in a `U64` | None: read from the bits, `F64.convert.from.bits 0x3FF0000000000000%u64` is 1 |

A literal too wide for its type is refused when the file is compiled, whatever its length. A closed value prints back as a literal: a byte or a word in hexadecimal, a fixed-width integer in decimal.

---

## Bits and bytes

- **A bit is a datum, not a truth value.** `Bit` and `Bool` are separate types, crossed by `Bit.convert.from.bool` and `Bit.convert.into.bool`.
- **The bitwise operations carry a dot**, `~.`, `&.`, `|.` and `^.`, apart from `Bool`'s `!`, `&&`, `||` and `^^`. They group as in C, `~.` tightest, then `&.`, `^.` and `|.`, so `(~. x &. y |. z)%byte` is `((~. x) &. y) |. z`.
- **A `Byte` shifts and rotates** by a `Nat0.Fast` count: a shift by eight places or more gives `Byte.Zero`, and a rotation by eight places gives the byte back (`Byte.rotation.left.period`).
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

- **A word has no byte order of its own.** It is its bytes, the most significant first: `0x1234%w16` is `Word.W16.introduction 0x12 0x34`. A byte order belongs to memory, where a word is laid out as bytes, so it appears only in the two conversions to and from a list of bytes below.
- **Each width has one literal key.** `%w16`, `%w32`, `%w64` and `%w128` read a literal in hexadecimal, the most significant digit first, and a closed word prints back the same way with every digit: `0x00ff%w16`. A decimal literal is refused, since a word is bits and not a number.
- **The bytes are read by significance.** `Word.W16.byte.one` and `Word.W16.byte.zero` give the most and the least significant byte, and `Word.W32.byte.three` to `Word.W32.byte.zero` the bytes from the most significant down, as far as `Word.W128.byte.fifteen`.
- **`~.`, `&.`, `|.` and `^.` act byte by byte**: `(0x00FF &. 0x0F0F)%w16` is `0x000F%w16`.
- **Shifts and rotations count places by significance**, a `Nat0.Fast` number of them: `Word.W16.shift.left 0x0080 1%nat0_fast` is `0x0100%w16`. `rotate.left` and `rotate.right` first take the count modulo the width, and `shift.left` and `shift.right` give `Zero` from the width on; a count below the width goes to a helper on `Nat.Fast`, `rotate.left.nat.fast` and so on, which reads its bits: `k :: 0` moves by `k` twice, `k :: 1` twice and one place more. A rotation by the full width gives the word back (`Word.W16.rotation.left.period`).
- **`convert.into.bytes e` lays a word out in the order `e`**, and `convert.from.bytes e` reads such a list back, or gives `None` when its length is wrong: `Word.W16.convert.into.bytes Endian.Little 0x1234` lists `0x34` then `0x12`, and with `Endian.Big` it lists `0x12` then `0x34`. Read back in the order it was laid out in, a word comes back unchanged (`Word.W16.conversion.bytes.section`).
- **Each operation is stated against the bytes.** Laid out as bytes, `x &. y` is `Byte.and` in every place (`Word.W16.conversion.bytes.conjunction`), and likewise `|.`, `^.`, `~.` and `Zero`. Each width proves these by computation alone.
- **The laws are those of `Byte`, taken byte by byte.** `Word.Laws` derives from the statements above, once for every width, the associativity, commutativity, identity and distributivity of `&.`, `|.` and `^.`, `x ^. x = Zero`, and `equality.reflection` (see the shared laws below). The rotation laws act on bits, not bytes, so each width proves its own.

---

## Fixed-width integers

The fixed-width integers come in pairs, one per width: `U8` and `I8` hold one byte, `U16` and `I16` two, `U32` and `I32` four, `U64` and `I64` eight, the most significant byte first. Every width is built the same way, so what this page says of `U8` holds of `U16`, `U32` and `U64` with the width changed, and what it says of `I8` holds of the other signed types.

- **The values compute in binary.** An unsigned value is read as a `Nat0.Fast` (`U8.convert.into.nat0.fast`), a signed one as a `Bin.Signed` (`I8.convert.into.bin.signed`), and `compare`, the literals and the printing all go through that value, so 64-bit arithmetic computes at once where a unary `Nat0` would build the value one successor at a time.
- **Each type names its modulus.** `U8.modulus` is 256 (2^8) as a `Nat.Fast`, `U64.modulus` is 2^64, and the laws are stated with it.
- **Each width proves its bit-level laws itself, and shares the rest.** `I8` wraps a `Byte` of its own and imports nothing of `U8`, and no width imports a narrower one; the laws that follow from the bit-level ones are proved once for every width, as [Shared laws](#shared-laws) describes.

---

## Unsigned integers

`U8`'s `+`, `-` and `*` wrap modulo `U8.modulus`, the `-` both the infix subtraction and the prefix two's complement: `(200 + 100)%u8` is `44`, and `(3 - 5)%u8` is `254`.

- **Subtraction has the laws of the other number types.** `U8.subtraction.specification` states `x - y = x + (- y)`, beside `subtraction.inversion.addition`, `addition.inversion.subtraction` and `subtraction.right.identity`; every width, signed or not, has the same four. `x - x = 0` follows from `subtraction.specification` and the right half of `addition.inverse`.

- **The carry and the borrow are returned.** `U8.add.with'.carry` and `U8.sub.with'.borrow` ripple a carry or a borrow through every place and return it with the result.
- **Every operation is stated against the value.** `U8.conversion.addition` is `convert.into.nat0.fast (x + y)%u8 = (x + y) %. modulus` in `Nat0.Fast`, the right side adding the values without wrapping, and `U8.conversion.shifting.left` makes a shift to the left a multiplication by a power of two.
- **Division and remainder return an `Option`.** `x /. y` and `x %. y` divide through `Nat0.Fast`, and give `None` when `y` is `0`: `(200 /. 7)%u8` is `Some 28` and `(200 %. 7)%u8` is `Some 4`. The quotient is never more than `x`, so it never wraps: `U8.conversion.division` makes its value the `Nat0.Fast` quotient, and `U8.conversion.modulo` does the same for the remainder.
- **The arithmetic is a ring.** `+` and `*` form one, `U8.convert.from.nat0.fast` and `U8.convert.from.bin.signed` read a number modulo `U8.modulus` (`U8.convert.from.bin.signed (-1)` is `255`), `U8.convert.into.bin.signed` gives the value as a `Bin.Signed`, and `U8.compare` orders by value.
- **A negative literal is refused.** Under `%u8` and the other unsigned keys, `- 1` is read as a negative literal and refused; the negation of a literal is written `- U8.One` or `U8.negate 1`.
- **The bounds are `U8.Zero` and `U8.Max`.** `U8.Max` is 255, every bit set; `U8.bound.lower` and `U8.bound.upper` put every value between the two, and `U8.bound.range` states the upper one for the value in `Nat0.Fast`.
- **Each flag says when the result is exact.** `U8.overflow.addition.specification` makes the carry of `add.with'.carry 0 x y` clear exactly when the sum of the values is below the modulus, and `U8.overflow.subtraction.specification` makes the borrow of `sub.with'.borrow 0 x y` clear exactly when `y <= x`: `U8.add.with'.carry 0 200 100` is `(1, 44)`, and `U8.sub.with'.borrow 0 3 5` is `(1, 254)`. A clear flag makes the result exact (`overflow.addition.exactness`, `overflow.subtraction.exactness`) and keeps the order (`overflow.addition.monotonicity`).
- **Multiplication returns its flag too.** `U8.mul.with'.overflow` returns the wrapped product with a flag, set when the product of the values is not below the modulus, so when the high half of the full product is not zero: `U8.mul.with'.overflow 16 16` is `(1, 0)`, and `U8.mul.with'.overflow 15 17` is `(0, 255)`. `U8.overflow.multiplication` states the flag, the exact product under a clear flag, and the order under a positive factor.
- **The successor stays in range away from the bounds.** `U8.incrementation.exactness` makes the value of `x + U8.One` one more than that of `x` for every `x` but `U8.Max`, and `U8.decrementation.exactness` does the same for `x - U8.One` and every `x` but `U8.Zero`.

---

## Signed integers

`I8`'s `+`, `-` and `*` wrap modulo `I8.modulus` as well: `(127 + 1)%i8` is `-128`, and so is `(- (-128))%i8`, while `(3 - 5)%i8` is `-2`.

- **Every operation is stated against the signed value.** The laws go through `I8.reinterpret.unsigned`, which reads the same bits as an unsigned number from 0 to 255 (its laws are the `I8.reinterpretation` ones, the bits being reinterpreted), and from it `I8.convert.into.bin.signed` takes the signed value.
- **The overflow is a flag.** `I8.add.with'.overflow` returns the sum with a flag, set when the operands share a sign that the sum does not; `I8.conversion.addition` makes `convert.into.bin.signed (x + y)` the sum `convert.into.bin.signed x + convert.into.bin.signed y` in `Bin.Signed` whenever that flag is clear.
- **The right shift is arithmetic.** `I8.shift.right` copies the sign bit, so a shift by one place halves the value rounding down (`I8.conversion.shifting.right.halving`), and `I8.shift.right (-1) 3` is still `-1`. A count of seven or more shifts by seven, which leaves the sign bit in every place.
- **The arithmetic is a ring.** `+` and `*` form one, `I8.convert.from.bin.signed` reads a number modulo `I8.modulus`, and `I8.compare` orders by the signed value, `-1` before `1`.
- **A value in range comes back.** `I8.conversion.retraction.nonnegative` and `I8.conversion.retraction.negative` make `convert.into.bin.signed (convert.from.bin.signed z)` equal to `z` for every `z` from -128 to 127, and `I8.conversion.boundedness` puts `convert.into.bin.signed x` in that range.
- **Division rounds toward zero and returns an `Option`.** `x /. y` divides through `Bin.Signed`, and gives `None` when `y` is `0`: `((-7) /. 2)%i8` and `(7 /. (-2))%i8` are both `Some (-3)`. Its one overflow, `(-128) /. (-1)`, wraps to `-128`. `I8.conversion.division.positive` and `I8.conversion.division.negative` make the quotient's value the `Bin.Signed` quotient, the second in every case but that one.
- **There is no signed remainder.** The remainder that goes with `/.` takes the sign of `x`: it is the remainder of the magnitudes, `(Bin.Signed.abs x %. d)%nat0_fast` for a divisor of magnitude `d`, negated when `x` is negative.
- **The bounds are `I8.Min` and `I8.Max`.** `I8.Min` is -128 and `I8.Max` is 127; `I8.bound.lower` and `I8.bound.upper` put every value between the two, and `I8.bound.range` states both for the signed value in `Bin.Signed`. `I8.negation.minimum` is `- I8.Min = I8.Min`, and `I8.negation.exactness` makes `convert.into.bin.signed (- x)` the negation of `convert.into.bin.signed x` for every other `x`.
- **Each flag says when the result is exact.** `I8.add.with'.overflow`, `I8.sub.with'.overflow` and `I8.mul.with'.overflow` return the wrapped result with a flag, and `I8.overflow.addition.specification`, `I8.overflow.subtraction.specification` and `I8.overflow.multiplication.specification` make the flag clear exactly when the result in `Bin.Signed` lies from -128 to 127: `I8.sub.with'.overflow (-128) 1` is `(1, 127)`, `I8.mul.with'.overflow 16 8` is `(1, -128)`, and `I8.mul.with'.overflow (-16) 8` is `(0, -128)`. A clear flag makes the result exact, and keeps the order, the product under a positive factor.
- **The wrapping is stated in `Bin.Signed`.** `I8.wrapping.additivity`, `I8.wrapping.negation` and `I8.wrapping.multiplicativity` make `convert.from.bin.signed` turn `Bin.Signed`'s `+`, `-` and `*` into `I8`'s, and `I8.wrapping.upper` and `I8.wrapping.lower` give the value of a sum past one end by less than the modulus.
- **The successor stays in range away from the bounds.** `I8.incrementation.exactness` makes `convert.into.bin.signed (x + I8.One)` one more than `convert.into.bin.signed x` for every `x` but `I8.Max`, and `I8.decrementation.exactness` does the same for `x - I8.One` and every `x` but `I8.Min`.

---

## Shared laws

The laws that follow from a width's bit-level laws are proved once, in a functor, and each width includes them. The width's file binds its own operations and laws to the functor's parameter in a module, and an `Include` places the functor's laws in the width's module, stated with the width's own operations: `U8.addition.associativity` reads `U8.add`, so `leibniz` rewrites with it.

| Functor | Binding module | Topics it gives | What the width supplies |
|---|---|---|---|
| `Modular.Laws` | `Residue` | `addition`, `subtraction`, `multiplication` | the value below the modulus and its `conversion` laws (`U8.conversion.*`, `I8.reinterpretation.*`) |
| `Unsigned.Laws` | `Width` | `bound`, `overflow`, `incrementation`, `decrementation`, `order`, `comparison` | the carry and borrow equations, `Max`, `compare` |
| `Signed.Laws` | `Width` | `bound`, `sign`, `wrapping`, `overflow`, `negation`, `incrementation`, `decrementation`, `order`, `comparison` | the signed value and its retractions, the flags, `Min`, `Max`, `compare` |
| `Word.Laws` | `Width` | `conversion`, `flipping`, `conjunction`, `disjunction`, `sejunction`, `equality` | the bytes of `Zero`, `~.`, `&.`, `|.` and `^.`, `conversion.bytes.section`, the rotation laws, `bits` |

- **`Modular.Laws` comes first.** Each width includes it right after its value laws, since the later laws of the file use the ring laws; `Unsigned.Laws` or `Signed.Laws` comes at the end, followed by the `Ordered` instance.
- **A word includes `Word.Laws` at the end**, followed by the `Comparable` instance, which takes `equality.reflection` from it.
- **A field is not an axiom.** Every `Parameter` of a module type is a field that each width defines or proves, and `Print Assumptions` of an included law is closed.

---

## Conversions

- **The two types of a width meet at its bytes**: `convert.into.byte` and `convert.from.byte` at 8 bits, `convert.into.word.w16` and `convert.from.word.w16` at 16, `convert.into.word.w32` and `convert.from.word.w32` at 32, `convert.into.word.w64` and `convert.from.word.w64` at 64, the same bytes in the same order. `I8.convert.from.byte (U8.convert.into.byte 255)` is `-1`, and so is `I64.convert.from.word.w64 (U64.convert.into.word.w64 18446744073709551615)`.
- **Any two types meet through the binary value.** `convert.from.nat0.fast` and `convert.from.bin.signed` read a value modulo the target's modulus, and the coercions below supply it: `U16.convert.from.nat0.fast x` keeps the low 16 bits of an `x : U32`, `U64.convert.from.nat0.fast` zero-extends it, `I64.convert.from.bin.signed` sign-extends an `I8`, and `I32.convert.from.nat0.fast` and `U32.convert.from.bin.signed` read the same 32 bits as the other type: `I32.convert.from.nat0.fast 4294967295%u32` is `-1`, and `U32.convert.from.bin.signed (-1)%i32` is `4294967295`.
- **Every fixed-width integer widens without being written**, as the number types do: an unsigned value stands wherever a `Nat0.Fast` is expected, a signed one wherever a `Bin.Signed` is. Each conversion is printed in the goal.
- **A unary value is reached through the binary one.** `Nat0.Fast.convert.into.nat0 (U8.convert.into.nat0.fast x)` is the value of `x` in `Nat0`, `Bin.Signed.convert.into.integer (I8.convert.into.bin.signed x)` that of a signed `x` in `Integer`, and `mutatis mutandis` moves a statement about the binary value there; computing is done in `Nat0.Fast` or `Bin.Signed`.

---

## Floating-point numbers

`F32` and `F64` are IEEE 754's binary32 and binary64. Each is its bits, a `U32` or a `U64`, and every operation computes on them; what this section says of `F32` holds of `F64` with the widths changed.

- **A float is read from its bits.** `F32.convert.from.bits` and `F32.convert.into.bits` cross to and from the `U32` that holds them: `F32.convert.from.bits 0x3F800000%u32` is 1, `0x80000000%u32` is -0, and `0x7FC00000%u32` is the quiet NaN `F32.nan.quiet`. There are no float literals.
- **The bits stand for a representation.** `F32.convert.into.representation` reads them as `Representation.Zero s`, `Representation.Infinity s`, `Representation.NaN s payload` or `Representation.Finite s m e`, the finite value being `(-1)^s * m * 2^e`, and `F32.convert.from.representation` writes one back; the two are inverse (`F32.conversion.representation.retraction`, `F32.conversion.representation.section`).
- **The ten classes of IEEE 754.** `F32.classify` answers one of `IEEE754.Classification`, from `SignalingNaN` to `PositiveInfinity` in the standard's order, and the tests `F32.test.zero`, `test.subnormal`, `test.normal`, `test.finite`, `test.infinite`, `test.nan`, `test.nan.signaling`, `test.nan.quiet` and `test.sign.minus` read it. `F32.zero.positive`, `zero.negative`, `infinity.positive`, `infinity.negative` and `nan.quiet` name the special values.
- **A finite value is a `Rational`.** `F32.convert.into.rational` gives the exact value of a zero or a finite number, and `None` for an infinity or a NaN (`F32.narrowing.rational.failure`). It is unary inside, so it states laws and is not for computing.
- **Rounding is to the nearest float.** `F32.round m s n d e` rounds `IEEE754.value s n d e`, the rational `(-1)^s * n / d * 2^e`, a tie going to the even significand under `IEEE754.Rounding.TiesToEven` and away from zero under `IEEE754.Rounding.TiesToAway`; past the largest finite number it gives an infinity. `F32.rounding.representability` keeps a value the format holds, and `F32.rounding.monotonicity` keeps the order.
- **The arithmetic rounds once.** `F32.add`, `F32.sub`, `F32.mul`, `F32.div` and `F32.root.square` take the rounding mode first: `F64.root.square IEEE754.Rounding.TiesToEven (F64.convert.from.bits 0x4000000000000000%u64)` is the float nearest to the square root of 2. The `specification` of a sum, a difference, a product and a quotient makes the result the exact result rounded (`F32.addition.specification`), and that of the square root makes it the float nearest to the root (`F32.radication.square.specification`), beside each operation's laws for a NaN, an infinity and a zero (`F32.addition.nan`, `F32.addition.zero`). `F32.negate` flips the sign bit and `F32.abs` clears it, a NaN's included.
- **`compare.totalOrder` is IEEE 754's `totalOrder`**, the standard's own term, spelled as it spells it. It orders the bits as sign and magnitude: -0 comes before +0, every NaN lies beyond the infinity of its sign, and two other numbers come in the numeric order (`F32.comparison.totalOrder.zero`, `F32.comparison.totalOrder.nan.positive`, `F32.comparison.totalOrder.nan.negative`, `F32.comparison.totalOrder.agreement`, `F32.comparison.totalOrder.monotonicity`). It is a total order: `F32_ordered` and `F64_ordered` make it an `Ordered` comparison with the strict relation `F32.totalOrder.LessThan`, so `Ordered.min`, `Ordered.max` and every law of `Ordered` hold.
- **`compare.numeric` compares the values.** It answers an `Option Comparison`: `None`, unordered, when either side is a NaN, and `Some Comparison.Equal` for -0 against +0, so `F32.compare.numeric F32.zero.negative F32.zero.positive` is `Some Comparison.Equal`. On two finite numbers it is the comparison of their rational values (`F32.comparison.numeric.agreement`), and +inf lies above every other value but a NaN, -inf below (`F32.comparison.numeric.infinity.positive`, `F32.comparison.numeric.infinity.negative`). Every value but a NaN equals itself (`F32.comparison.numeric.reflexivity`), and swapping the sides transposes the answer (`F32.comparison.numeric.antisymmetry`); unordered at a NaN, it has no `Ordered` instance.
- **The laws are proved once for every format.** `IEEE754.Format` is what a format supplies -- its widths, precision, bias and exponent range, and its bits read as a number below the modulus -- `F32.Format` and `F64.Format` fill it with closed computations, and `Include IEEE754.Laws Format` places every law in the format's module, stated with its own operations.
- **The operators are then the numbers' own**: `(x + y)%nat0_fast`, with `x` and `y` of type `U8`, adds their values without wrapping, where `(x + y)%u8` wraps.
