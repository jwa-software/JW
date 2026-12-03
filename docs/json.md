<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# JSON

`Coding/Serialization/Json.v` holds `Json`, a value of JSON as [RFC 8259](https://www.rfc-editor.org/rfc/rfc8259) describes it, the generator that writes it as JSON text, and the parser that reads it back.

---

## The value

| Constructor | Holds | JSON text |
|:---|:---|:---|
| `Json.Null` | nothing | `null` |
| `Json.Boolean b` | a `Bool` | `true`, `false` |
| `Json.Number m x` | a significand and an exponent of ten, both `Bin.Signed` | `15e-1`, `42` |
| `Json.String s` | a `Utf8.String` | `"text"` |
| `Json.Array l` | a `List Json` | `[1,2]` |
| `Json.Object l` | a `List (Utf8.String * Json)`, the members | `{"a":null}` |

- **A number is an exact decimal.** `Json.Number m x` is `m` times ten to the power `x`, so every number the grammar can write is held without loss: `1.5` is `Json.Number 15 (-1)`. One value has many terms: `Json.Number 150 (-2)` is the same number.
- **An object keeps what its text says.** Its members are a list, in their order, and a name may occur twice, as the RFC allows.
- **One test per constructor.** `Json.test.null`, `Json.test.boolean`, `Json.test.number`, `Json.test.string`, `Json.test.array` and `Json.test.object` answer `true` exactly on the values of their constructor, by the laws `Json.classification.null.specification`, `Json.classification.boolean.specification` and so on.
- **One accessor per constructor that holds a value.** `Json.boolean`, `Json.number`, `Json.string`, `Json.array` and `Json.object` answer `Some` of what the constructor holds, or `None`; `number` answers the pair of significand and exponent. Each has a `specification` and an `injectivity` law in a topic of its name.
- **A member is looked up by name.** `Json.member name j` is `Some` of the value of the member named `name` when `j` is an object, and `None` when no member has the name or `j` is no object. Of two members with one name the later one stands: in the object read from `{"b":true,"a":null,"b":false}`, `Json.member "b"` is `Some (Json.Boolean false)`. `Json.member.projection` states that the answer is what `Map.Sorted.find` answers in `Map.Sorted.convert.from.list Utf8.String.compare l`, the map of the members `l`, so `Option.map (Map.Sorted.convert.from.list Utf8.String.compare) (Json.object j)` is the map of an object for many lookups. `Json.member.retrieval` and `Json.member.independence` state what a last member does to the answer, and `Json.member.absence` the answer on a value that is no object.
- **A part is selected by a path.** A `Json.Path` is a list of `Json.Selector`s, each `Json.Selector.Name` of a member or `Json.Selector.Index` of an array element, a `Nat0.Fast` counted from 0, the name and index selectors of RFC 9535; a path of them is that RFC's Normalized Path, which locates at most one value. `Json.child s j` takes one step, through `Json.member` or `List.nth`, and `Json.select p j` takes them all, `None` as soon as one finds nothing: in the value of `{"a":[null,true,15e-1,"b"]}`, the path `Name "a" :: Index 3 :: []` selects `Some (Json.String "b")`, and `Index 0 :: []` selects `None`. `Json.selection.identity` states `select [] j = Some j`, `Json.selection.composition.over.concatenation` that `p ++ q` selects what `q` selects in what `p` selects, and `Json.selection.name` and `Json.selection.index` that a path of one step is `member` and `List.nth`.
- **Induction reaches inside the lists.** `Json.induction` gives the hypothesis for every element of an array and every value of an object, as `List.All`: `match j with | Null | Boolean b | Number m x | String s | Array l all | Object l all end per Json.induction`.

---

## Equality

`Json` is `Comparable`: `Comparable.equal_to j k` is `true` exactly when `j = k` (see [Order](order.md)). It compares terms, not numbers: it tells `15e-1` from `150e-2`, and an object from the same members in another order.

---

## The generator

RFC 8259 calls a program that writes JSON text a generator.

- **The text of a value.** `Json.convert.into.utf8.string j` is the JSON text of `j`, with no whitespace: `{"a":[null,true,15e-1,"b"]}`. It is also named `Json.generator.utf8.string`, the same constant: the laws of reading, which stand before the readers by descent, are stated with that name.
- **A number** is its significand in decimal, a `-` before a negative one, then, when the exponent is not zero, `e` and the exponent: `42`, `-7e3`, `15e-1`.
- **A string** stands between quotation marks. The quotation mark and the reverse solidus are escaped as `\"` and `\\`; the control characters U+0000 to U+001F take the short forms `\b`, `\t`, `\n`, `\f` and `\r` where they have one, and `\u00xx` otherwise. Every other character is written as it is, so text past ASCII stays UTF-8.
- **An array and an object** list their elements and members in order, separated by `,`, a member as its quoted name, `:` and its value.

---

## The parser

RFC 8259 calls a program that reads JSON text a parser.

- **The value of a text.** `Json.convert.from.utf8.string s` is `Result.Ok` of the value the JSON text `s` holds, or `Result.Error` of why `s` is no JSON text and where (see [Refusals](#refusals)): the text `{"a":[null,true,15e-1,"b"]}` gives `Result.Ok` of the value the generator wrote it from. Whitespace, that is spaces, tabs, line feeds and carriage returns, may stand around the value and between its parts. `Result.convert.into.option` turns the answer into an `Option` where the reason does not matter.
- **Strict to the grammar.** A text that the grammar of RFC 8259 does not produce is refused: an empty text, a comma before a closing bracket or brace (`[1,]`), a leading zero (`01`), a point with no digit after it (`1.`), a number opening with a point or a `+` (`.5`, `+1`), a second value after the first (`1 2`), single quotes, a control character written as it is inside a string, and a reverse solidus before anything but `"`, `\`, `/`, `b`, `f`, `n`, `r`, `t` or `u` and four hexadecimal digits.
- **A lone surrogate is refused.** The grammar allows `"\uD800"`, which encodes no character, and section 8.2 of the RFC leaves such a text to the parser; a `Utf8` cannot hold it, so `Json.convert.from.utf8.string` refuses it. A surrogate pair, `\uD83D` followed by `\uDE00`, is read as the one character past U+FFFF it stands for.
- **A number is read exactly as written.** Its digits are the significand, and the exponent is the one written less the digits after the point: `1.50` is `Json.Number 150 (-2)`, not `Json.Number 15 (-1)`.
- **An object keeps its members as written**, in their order and with a repeated name kept twice.
- **The readers run on fuel.** `Json.read.value`, `Json.read.elements` and `Json.read.members` call each other on what is left of the text, which is no part of their argument, so they run on a fuel, a `Nat.Fast`. The three together are a `Json.read.Readers`: `Json.read.step` builds them on one more unit of fuel from the readers on one less, and the readers on fuel `f` are `Json.read.step` taken `f` times from `Json.read.exhausted`, which refuses with `OutOfFuel`. `Json.read.iterate` takes the steps off the bits of `f`, and `Json.fuel.succession` states that one more unit of fuel is one more step. `Json.read.value` looks for the end of the text first, so a text that ends before its value is refused as `UnexpectedEnd` on every fuel. `Json.convert.from.utf8.string.fast` gives them `Json.fuel 1 l`, two for each character and one more, which is always enough.
- **`Json.convert.from.utf8.string` reads by descent, with no fuel.** `Json.descend.value`, `Json.descend.elements` and `Json.descend.members` are one well-founded recursion, each call on a shorter rest, and each answer carries the evidence that its rest is a suffix of the text, as a `Sigma`. It gives every text the answer `Json.convert.from.utf8.string.fast` gives, by `Json.conversion.utf8.string.agreement`; the fuel makes the latter the faster to compute in Rocq.

---

## Refusals

`Json.Error`, a type nested in `Json`, is the reason a text is refused. `Json.convert.from.utf8.string` pairs it with a position, a `Nat0.Fast`: the number of characters of the text before the point where reading stopped, counted from 0.

| Reason | When | Example, at |
|:---|:---|:---|
| `Json.Error.UnexpectedEnd` | the text ends where more must follow | the empty text, at 0; `[1`, at 2 |
| `Json.Error.UnexpectedCharacter` | a character stands where it cannot | `[1,]`, at 3; `+1`, at 0 |
| `Json.Error.InvalidEscape` | a reverse solidus before anything but `"`, `\`, `/`, `b`, `f`, `n`, `r`, `t` or `u` and four hexadecimal digits | `"a\x"`, at 2 |
| `Json.Error.LoneSurrogate` | a `\u` escape of a surrogate without its pair | `"\uD800"`, at 1 |
| `Json.Error.ControlCharacter` | U+0000 to U+001F written as it is inside a string | a line feed inside quotes, at 1 |
| `Json.Error.TrailingInput` | anything but whitespace after the value | `1 2`, at 2; `01`, at 1 |
| `Json.Error.OutOfFuel` | a reader runs out of fuel | never from `Json.convert.from.utf8.string` |

- **An escape is refused where it opens.** The position of a bad escape or a lone surrogate is that of its reverse solidus.
- **A reader refuses on the rest of its list.** Below `Json.convert.from.utf8.string`, a refusal holds the characters from the point it stopped at instead of a count: `Json.read.number` refuses `1.` with `UnexpectedEnd` and the empty rest.

---

## The laws of the parser

- **`Json.conversion.utf8.string.agreement`**: `convert.from.utf8.string s = convert.from.utf8.string.fast s` for every text `s`, from `Json.descent.agreement`, which shows the three readers by descent giving what the readers on fuel give, on every fuel `fuel f l`.
- **`Json.conversion.utf8.string.section`** and **`Json.conversion.utf8.string.inexhaustibility`**: the two laws below, for `convert.from.utf8.string`, by the agreement.
- **`Json.conversion.utf8.string.fast.section`**: `convert.from.utf8.string.fast (convert.into.utf8.string v) = Result.Ok v` for every value `v`.
- **`Json.conversion.utf8.string.fast.inexhaustibility`**: `convert.from.utf8.string.fast s` is never `Result.Error (Json.Error.OutOfFuel, n)`. Each reader has its own `inexhaustibility` law under `Json.reading`, and the three readers on fuel are covered together on every fuel `fuel f l`.
- **`Json.reading.value.sufficiency`**: `read.value (fuel f l) l = read.value (fuel 1 l) l` for every `f`. Every larger fuel is `fuel f l` for some `f`, so more fuel never changes the answer, and a text that `convert.from.utf8.string.fast` refuses is refused on any fuel.
- **`Json.reading.value.inversion`**: the text the generator writes is read back on any fuel from `fuel 1` on, followed by anything that does not go on with a number.
- **`Json.reading.<reader>.consumption`**: each reader that does not refuse hands back a suffix of what it was given.
