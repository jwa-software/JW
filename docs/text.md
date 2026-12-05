<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Text

`Principia.Coding` holds the text types under `Coding/Text/`:

| Type | What it is | Literals |
|:---|:---|:---|
| `Literal.Byte` | A byte of a string literal, the form the literal arrives in; it lives in `Types.Literal` | `0x41%literal_byte` |
| `Ascii` | A character of one byte: ASCII below 128, Latin-1 from 128 to 255 | One character: `"A"%ac`, `""""%ac` (a quote) |
| `Ascii.String` | A string of `Ascii` characters | `"abc"%a`, `""%a` (empty), `"a""b"%a` |
| `Utf8` | A Unicode character, held as the one to four bytes UTF-8 spells it with | One character: `"A"%utf8c`, `""""%utf8c` (a quote) |
| `Utf8.String` | A string of `Utf8` characters | `"abc"%utf8`, `""%utf8` (empty), `"a""b"%utf8` |

Where one of these types is expected, the key can go: `Ascii.convert.into.byte "z"`, `Ascii.String.length "four"`, `Utf8.String.length "four"`. A quote inside a literal is written twice; a backslash escapes nothing.

---

## How a literal is read

1. **Rocq reads the literal as the UTF-8 bytes it is written in.** The plugin behind `String Notation`, loaded by `theories/Types/Literal/Literal.v`, hands them over as a `List Literal.Byte`: `"ab"` is `x61 :: x62 :: []`, and a character from U+0080 to U+00FF is two bytes, U+00E9 being `xc3 :: xa9 :: []`.
2. **The type reads the list.** Each type's `convert.from.literal.bytes` answers `Some` with the value or `None`, and `None` refuses the file when it is compiled: `""%ac` and `""%utf8c`, `"ab"%ac` and `"ab"%utf8c`, and, for `Ascii` and `Ascii.String`, any character above U+00FF.
3. **A closed value prints back** through `convert.into.literal.bytes`, as the same bytes.

The plugin finds each type by the name it is registered under, and every registration sits in the type's own file: `Literal.Byte` as `core.byte.type`, `List` as `core.list.type`, `Option` as `core.option.type`. It builds terms by constructor position, so `Literal.Byte` has one constructor per byte value, `x00` to `xff` in code order, and `List.Nil` and `List.Cons` stay its first and second constructors.

---

## Ascii

`Ascii` wraps a `Byte` and is not one: `Byte.flip "A"%ac` is a type error, and `Ascii.convert.into.byte` and `Ascii.convert.from.byte` cross between the two.

- **The codes:** 0 to 127 are ASCII; 128 to 255 are Latin-1, which maps them one to one onto U+0080 to U+00FF.
- **The byte conversions:** `Ascii.conversion.byte.retraction` is `convert.into.byte (convert.from.byte b) = b`, and `Ascii.conversion.byte.section` is `convert.from.byte (convert.into.byte c) = c`.
- **Reading and printing agree:** `Ascii.conversion.literal.bytes.section` states `convert.from.literal.bytes (convert.into.literal.bytes c) = Some c` for every character.
- **Control characters print as they are:** a newline prints as a line break between the quotes, and DEL or U+0080 print as nothing visible, though they read back.
- **Characters are ordered by their codes.** `Ascii.convert.into.u8` gives the code as a `U8`, and `Ascii.compare`, `<`, `<=`, `Ascii.min` and `Ascii.max` go by it: `("A" < "a")%ac`. The instance `Ascii.Ascii_ordered` carries the order's laws.
- **The classes are ASCII only.** `Ascii.test.digit`, `test.en.upper`, `test.en.lower`, `test.en.letter` and `test.whitespace` answer a `Bool`, and a Latin-1 letter such as U+00E9 is no letter. Each class is pinned to its range of codes by its specification, `Ascii.classification.digit.specification` stating `test.digit c = true` exactly from code 0x30 to 0x39.
- **Case changes only the 52 ASCII letters.** `Ascii.case.en.upper` clears the bit 0x20 of a lower case letter and `Ascii.case.en.lower` sets it on an upper case one; every other character stays as it is (`Ascii.casing.en.upper.invariance`), and a letter changed and changed back is itself (`Ascii.casing.en.lower.inversion.upper`).

---

## Ascii.String

`Ascii.String` wraps a `List Ascii`, the first character first; `Ascii.String.convert.into.list` and `Ascii.String.convert.from.list` cross between the two, with `conversion.list.retraction` and `conversion.list.section`.

- **Operations:** `Ascii.String.empty`, `Ascii.String.concat`, written `(s ++ t)%a`, and `Ascii.String.length`, a `Nat0.Fast`: `("ab" ++ "c")%a` is `"abc"%a`.
- **Laws:** `Ascii.String.concatenation.associativity` and `Ascii.String.concatenation.identity` make `concat` and `empty` a monoid, the instance `Ascii_String_concat_monoid`, and `Ascii.String.length.additivity.over.concatenation` states `length (s ++ t) = length s + length t`.
- **Reading and printing agree:** `Ascii.String.conversion.literal.bytes.section` states `convert.from.literal.bytes (convert.into.literal.bytes s) = Some s` for every string.
- **Decimal digits as text.** `Ascii.String.convert.from.dec` writes `Literal.DEC.Unsigned` as the characters `0` to `9`: `Ascii.String.convert.from.dec (Nat0.Fast.convert.into.dec 1100%nat0_fast)` is `"12"%a`. Two numerals with the same text have the same digits (`Ascii.String.conversion.dec.injectivity`).
- **Case applies to every character:** `Ascii.String.case.en.upper "Hello, World"` is `"HELLO, WORLD"%a`, and `Ascii.String.case.en.lower` goes the other way; both keep the length and distribute over `++`.
- **Indexing counts from 0.** `Ascii.String.get s i` is `Some` of the character at position `i`, a `Nat0.Fast`, exactly when `i < length s` (`Ascii.String.indexing.specification`), and `None` from there on: `Ascii.String.get "abc" 1%nat0_fast_decimal` is `Some "b"%ac`.
- **A substring stops where the string does.** `Ascii.String.substring s start len` takes `len` characters from position `start`, fewer near the end: `Ascii.String.substring "Hello, World" 7%nat0_fast_decimal 5%nat0_fast_decimal` is `"World"%a`, and `substring s 0 (length s)` is `s` (`Ascii.String.substring.identity`).
- **Strings are ordered lexicographically** by their characters' codes, a proper prefix first: `"Apple" < "apple" < "apply"` and `"app" < "apple"`. `Ascii.String.compare` is `List.compare Ascii.compare`, and the instance `Ascii.String.Ascii_String_ordered` carries the order's laws.
- **A string is a container of its characters.** `Ascii.String.Contains c s` states that `c` is in `convert.into.list s`, and the instances `Ascii_String_container` and `Ascii_String_sized` read it and `length`: `("abc"%a contains_member "b"%ac)%container` holds, and `Sized.cardinality "abc"%a` is `3`. `Ascii.String.test.member "b"%ac "abc"%a` tests it as a `Bool` and is `true` (`Ascii.String.membership.reflection`). `Ascii_String_iterable` walks the characters in order. See the interfaces of [Collections](collections.md).

---

## Utf8

`Utf8` holds a Unicode character, U+0000 to U+10FFFF without the surrogates U+D800 to U+DFFF, as the bytes UTF-8 spells it with, the first byte first.

- **Four constructors, one per length.** Each takes its bytes and a proof that they spell a character, by the rules of RFC 3629, section 4. Below, `x` is a bit of the character's code:

  | Constructor | Bytes | Characters |
  |:---|:---|:---|
  | `Utf8.OneByte` | `0xxxxxxx` | U+0000 to U+007F |
  | `Utf8.TwoBytes` | `110xxxxx 10xxxxxx` | U+0080 to U+07FF |
  | `Utf8.ThreeBytes` | `1110xxxx 10xxxxxx 10xxxxxx` | U+0800 to U+FFFF, without U+D800 to U+DFFF |
  | `Utf8.FourBytes` | `11110xxx 10xxxxxx 10xxxxxx 10xxxxxx` | U+10000 to U+10FFFF |

- **Only characters can be built.** The proof is `Assert` of a check on the bytes, such as `Utf8.test.bytes.two`: it is `I` where the check computes to `true`, and there is none where it computes to `false`. `Utf8.TwoBytes 0xc3%byte 0xa9%byte I` is U+00E9, while `Utf8.TwoBytes 0xc0%byte 0x80%byte I` is a type error, `C0 80` being U+0000 spelled a second time. Such overlong spellings, the surrogates and anything past U+10FFFF are refused alike.
- **The byte conversions:** `Utf8.convert.into.bytes` gives the bytes, and `Utf8.convert.from.bytes` answers `Some` when a list spells exactly one character and `None` otherwise, building the character through `Assert.guard`. `Utf8.conversion.bytes.section` states `convert.from.bytes (convert.into.bytes c) = Some c`, `Utf8.conversion.bytes.inversion` that `convert.from.bytes l = Some c` only for `l = convert.into.bytes c`, and `Utf8.conversion.bytes.injectivity` that two characters with the same bytes are equal.
- **Reading and printing agree:** `Utf8.conversion.literal.bytes.section` states `convert.from.literal.bytes (convert.into.literal.bytes c) = Some c` for every character.
- **Latin-1 joins it to `Ascii`.** `Utf8.convert.from.ascii` reads an `Ascii` character as U+0000 to U+00FF, and `Utf8.convert.into.ascii` gives it back, `None` from U+0100 on: `Utf8.conversion.ascii.retraction` states `convert.into.ascii (convert.from.ascii a) = Some a`, and `Utf8.conversion.ascii.inversion` that `convert.into.ascii c = Some a` only for `c = convert.from.ascii a`.
- **Each character has its code point.** `Utf8.convert.into.u32` gives it as a `U32`, and `Utf8.convert.from.u32` answers `Some` of the character a code stands for and `None` for a surrogate or a code past U+10FFFF: `Utf8.convert.into.u32 "A"` is `0x41%u32`, `Utf8.convert.from.u32 0x20ac%u32` is U+20AC, the euro sign, and `Utf8.convert.from.u32 0xd800%u32` is `None`. `Utf8.conversion.u32.section` states `convert.from.u32 (convert.into.u32 c) = Some c`, `Utf8.conversion.u32.inversion` that `convert.from.u32 u = Some c` only for `convert.into.u32 c = u`, and `Utf8.conversion.u32.injectivity` that two characters with one code are equal. `Utf8.encode` and `Utf8.decode` are the bit layouts in between, from a code to its bytes and back.
- **Characters are ordered by their codes.** `Utf8.compare`, `<`, `<=`, `Utf8.min` and `Utf8.max` go by `Utf8.convert.into.u32`: `("A" < "a")%utf8c`. The instance `Utf8.Utf8_ordered` carries the order's laws.
- **The classes and case are those of `Ascii`.** `Utf8.test.digit`, `test.en.upper`, `test.en.lower`, `test.en.letter` and `test.whitespace` hold of the same ranges as `Ascii`'s, each pinned by its specification. `Utf8.case.en.upper` and `Utf8.case.en.lower` change the 52 ASCII letters by `Ascii.case.en.upper` and `Ascii.case.en.lower` and leave every other character as it is, U+00E9 and U+20AC included. `Utf8.conversion.ascii.casing.en.upper` states `case.en.upper (convert.from.ascii a) = convert.from.ascii (Ascii.case.en.upper a)`, and `Utf8.casing.en.upper` and `Utf8.casing.en.lower` hold the laws `Ascii` has.
- **Classes a reader needs.** `Utf8.test.c0.control c` holds of U+0000 to U+001F, the C0 controls of ISO/IEC 6429. `Utf8.test.code.unit c b` holds when `c` is the one byte `b`. `Utf8.convert.into.dec c` is the decimal digit `c` spells, as the constructor of `Literal.DEC.Unsigned` that writes it, and `Utf8.convert.into.hex c` the value of a hexadecimal digit in either case, each `None` for any other character. `Json` reads its text with them.

---

## Utf8.String

`Utf8.String` wraps a `List Utf8`, the first character first; `Utf8.String.convert.into.list` and `Utf8.String.convert.from.list` cross between the two, with `conversion.list.retraction` and `conversion.list.section`.

- **Operations:** `Utf8.String.empty`, `Utf8.String.concat`, written `(s ++ t)%utf8`, and `Utf8.String.length`, a `Nat0.Fast` that counts characters, not bytes: `("ab" ++ "c")%utf8` is `"abc"%utf8`.
- **Laws:** `Utf8.String.concatenation.associativity` and `Utf8.String.concatenation.identity` make `concat` and `empty` a monoid, the instance `Utf8_String_concat_monoid`, and `Utf8.String.length.additivity.over.concatenation` states `length (s ++ t) = length s + length t`.
- **The byte conversions:** `Utf8.String.convert.into.bytes` gives each character's bytes in turn, and `Utf8.String.convert.from.bytes` reads a list of bytes as characters, answering `None` when any part of it spells none, a sequence cut short included. The five bytes `C3 A9 E2 82 AC` read as two characters, U+00E9 and U+20AC, of `length` 2. `Utf8.String.conversion.bytes.section` and `Utf8.String.conversion.bytes.injectivity` hold as they do for `Utf8`.
- **Reading and printing agree:** `Utf8.String.conversion.literal.bytes.section` states `convert.from.literal.bytes (convert.into.literal.bytes s) = Some s` for every string.
- **Latin-1 joins it to `Ascii.String`.** `Utf8.String.convert.from.ascii.string` and `Utf8.String.convert.into.ascii.string` convert character by character, `Utf8.String.convert.from.ascii.string "ab"%a` being `"ab"%utf8`, with `conversion.ascii.string.retraction`, `conversion.ascii.string.inversion` and `conversion.ascii.string.preservation.length`.
- **Decimal digits as text.** `Utf8.String.convert.from.dec` writes `Literal.DEC.Unsigned` as the characters `0` to `9`: `Utf8.String.convert.from.dec (Nat.Fast.convert.into.dec 1111%nat_fast)` is `"15"%utf8`. Two numerals with the same text have the same digits (`Utf8.String.conversion.dec.injectivity`).
- **Case applies to every character:** `Utf8.String.case.en.upper "Hello, World"` is `"HELLO, WORLD"%utf8`, and `Utf8.String.case.en.lower` goes the other way; both keep the length and distribute over `++`.
- **Indexing counts characters from 0, not bytes.** `Utf8.String.get s i` is `Some` of the character at position `i` exactly when `i < length s` (`Utf8.String.indexing.specification`), and `None` from there on: in the string of `a`, U+20AC and `b`, position 2 is `b`, though `b` is its fifth byte.
- **A substring counts characters too, and stops where the string does.** `Utf8.String.substring s start len` takes `len` characters from position `start`, fewer near the end: `Utf8.String.substring "Hello, World" 7%nat0_fast_decimal 5%nat0_fast_decimal` is `"World"%utf8`, and `substring s 0 (length s)` is `s` (`Utf8.String.substring.identity`).
- **Strings are ordered lexicographically** by their characters' codes, a proper prefix first: `"Apple" < "apple"` and `"app" < "apple"`. `Utf8.String.compare` is `List.compare Utf8.compare`, and the instance `Utf8.String.Utf8_String_ordered` carries the order's laws.
- **A string is a container of its characters.** `Utf8.String.Contains c s` states that `c` is in `convert.into.list s`, and the instances `Utf8_String_container` and `Utf8_String_sized` read it and `length`, which counts characters: `("abc"%utf8 contains_member "b"%utf8c)%container` holds, and `Utf8.String.test.member "b"%utf8c "abc"%utf8` tests it as a `Bool` (`Utf8.String.membership.reflection`). `Utf8_String_iterable` walks the characters in order. See the interfaces of [Collections](collections.md).
