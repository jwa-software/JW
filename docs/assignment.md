<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Assignment

`Types/Former/Assignment.v` holds `Assignment K V`, a key of `K` given a value of `V`, and the two operations of McCarthy's theory of arrays, read on functions: `select` reads a function at a key, and `store` gives it a new value there.

---

## The type

| Constructor | Written | Holds |
|:---|:---|:---|
| `Assignment.introduction k v` | `[k := v]` | the key `k` and the value `v` |

- **The brackets are those of substitution.** In the lambda calculus `M[x := N]` puts `N` for `x` in `M`. Here the assignment stands alone, and `store` puts it into a function.
- **Why brackets.** A bare `k := v` cannot be a notation: Rocq would read the `T := ...` of every typed definition, `Inductive T : Type := ...` among them, as one, in every file that imports it. Inside the brackets `:=` means the assignment and nothing else.
- **The scope.** The notation lives in `principia_assignment_scope` under the key `%assignment`, bound to the type, so an argument that takes an assignment needs no key: `Assignment.McCarthy.store f [k := v]`. Elsewhere write `[true := false]%assignment`.
- **The parts.** `Assignment.key [k := v]` is `k` and `Assignment.value [k := v]` is `v`.
- **Equality.** `Assignment.equal_to` compares the keys and the values with their `Comparable` tests, `Assignment.equality.reflection` states that it decides equality, and `Assignment_comparable` makes an assignment `Comparable` when its key and value types are.

## McCarthy's store and select

`Assignment.McCarthy` holds the two operations and their laws, under the name of the theory they come from.

- **`select f k`** is `f k`: the value of `f` at `k`. It has a name of its own so that the laws read as the theory states them.
- **`store f [k := v]`** is `f` with `v` at `k` and every other key left as it was. Whether a key is `k` is decided by `Comparable K`: `Assignment.McCarthy.store (fun (_ : Bool) . true) [true := false]` is `false` at `true` and `true` at `false`.

| Law | Statement |
|:---|:---|
| `inverse` | `select (store f [k := v]) k = v`: `select` is a left inverse of `store` at `k` |
| `preservation` | `~ (j = k) -> select (store f [k := v]) j = select f j` |
| `absorption` | `select (store (store f [k := a]) [k := b]) j = select (store f [k := b]) j` |
| `commutativity` | `~ (k1 = k2) ->` stores at `k1` and `k2` give the same value at every `j` in either order |
| `identity` | `select (store f [k := select f k]) j = select f j` |

- **Two axioms and three consequences.** `inverse` and `preservation` are the read-over-write axioms of the theory of arrays; the other three follow from them. `inverse`, `absorption` and `identity` are also the laws of a lens, where they are called PutGet, PutPut and GetPut.
- **Stated key by key.** Two functions are not equal in Rocq for agreeing at every key, so `absorption`, `commutativity` and `identity` compare the two sides at an arbitrary `j`.
