<!--
SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
-->

# Collections

`JW.Data` holds the containers, and the interfaces they share, under `Data/Collection/`:

| Type | What it is | Written as |
|:---|:---|:---|
| `List A` | Any number of elements of type `A`, in order | `(1 :: 2 :: 3 :: [])%list`, `[]%list` (empty) |
| `NonEmptyList A` | One element or more, in order | `(1 :: 2 :: [3])%non_empty_list`, `[1]%non_empty_list` |
| `Tree.Binary A` | A leaf, which holds nothing, or a node: one element between two subtrees | `Tree.Binary.Node Tree.Binary.Leaf 1 Tree.Binary.Leaf` |
| `Tree.Avl A` | A binary tree that stores at each node the height of the subtree there | `Tree.Avl.Node Tree.Avl.Leaf 1 Tree.Avl.Leaf 1` |
| `Menge.Sorted cmp` | A set of elements in the order `cmp` decides, held in an AVL tree with the proof of its rules | `Menge.Sorted.insert 1 (Menge.Sorted.empty Nat0.compare)` |
| `Map.Sorted cmp V` | A map from keys to values of type `V`, the keys in the order `cmp` decides, held in an AVL tree of pairs with the proof of its rules | `Map.Sorted.insert 1 true (Map.Sorted.empty Nat0.compare)` |

`Tree.Bst` is a module beside them and not a type of its own: it holds the rule that makes a `Tree.Binary` a search tree, and the operations that follow that rule.

`From JW Require Import Data.Collection.All` brings the six types, `Tree.Bst`, the interfaces, and what their operations and laws name: the types `Nat0`, `Nat`, `Bool`, `Option`, `Product` and `Comparison`, the class `Comparable`, and `Assert`, which reads a `Bool` as a proposition. The examples on this page take their numbers in `Nat0` and are written with `jw_list_scope` and `jw_nat0_scope` open.

---

## List

`List` has the ctors `List.Nil` and `List.Cons`, written `[]` and `a :: l`. Its notations live in `jw_list_scope`, under the key `%list`.

- **Building:** `l1 ++ l2` is `List.concat`, and `List.append l a` puts `a` after the last element: `(1 :: 2 :: []) ++ (3 :: [])` and `List.append (1 :: 2 :: []) 3` are both `1 :: 2 :: 3 :: []`. `List.replicate 3 7` is `7 :: 7 :: 7 :: []`.
- **Length and order:** `List.length l`, written `(|| l ||)`, is a `Nat0`, and `List.reverse (1 :: 2 :: 3 :: [])` is `3 :: 2 :: 1 :: []`.
- **Every element at once:** `List.map Nat0.inc (1 :: 2 :: [])` is `2 :: 3 :: []`, `List.filter (Nat0.le 2) (1 :: 2 :: 3 :: [])` keeps `2 :: 3 :: []`, `List.count` counts what `List.filter` keeps, and `List.fold_right Nat0.add 0 (1 :: 2 :: 3 :: [])` is `6`, with `List.folding.right.composition.over.concatenation` stating how it meets `++`. `List.fold_left f z` works from the left with the accumulator first, so folding `fun acc a . a :: acc` from `[]` over `1 :: 2 :: 3 :: []` gives `3 :: 2 :: 1 :: []`; `List.folding.left.composition.over.concatenation` states how it meets `++`, and `List.folding.left.reversal` that it is `List.fold_right` over the reversed list with the arguments of `f` swapped. `List.partition` gives what a test accepts and what it rejects, `List.zip` pairs two lists as far as the shorter one goes, and `List.unzip` splits a list of pairs.
- **The ends return an `Option`**, `None` on the empty list: `List.head`, `List.last`, `List.tail`, `List.initial` (all but the last element) and `List.pop` (the head with the tail). `List.head (5 :: 6 :: 7 :: [])` is `Some 5`, and `List.initial` of the same list is `Some (5 :: 6 :: [])`.
- **Indexing counts from 0.** `List.nth l i` is `Some` of the element at position `i` exactly when `i < (|| l ||)` (`List.indexing.specification`), and `None` from there on: `List.nth (5 :: 6 :: 7 :: []) 1` is `Some 6`.
- **A list splits at a position.** `List.take n l` is the first `n` elements and `List.drop n l` the rest, all of `l` and nothing where `l` is shorter: `List.take 2 (5 :: 6 :: 7 :: [])` is `5 :: 6 :: []`, and `take n l ++ drop n l = l` (`List.splitting.decomposition`).
- **Membership and the quantifiers are propositions.** `List.Contains a l` is written `l contains_member a` or `a belongs_to l`, and its negation `l does_not_contain_member a` or `a does_not_belong_to l`. `List.All P l` and `List.Any P l` state that every element, or some element, satisfies `P`; `List.quantification.all.specification` and `List.quantification.any.specification` state both through membership.
- **Numbers:** `List.sum` and `List.product` fold a `List Nat0`. `List.range 2 5` is `2 :: 3 :: 4 :: []` and `List.range_inclusive 2 5` reaches `5` as well; a range whose `stop` is not past its `start` is empty. `List.range.membership.specification` states `range start stop contains_member i <-> start <= i /\ i < stop`.
- **An order is an argument.** `List.insert`, `List.insertion_sort`, `List.maximum_of` and `List.minimum_of` take a test `le : A -> A -> Bool` that answers whether its first argument may come first, and `List.Sorted le l` states that every element may precede all that follow it. `List.insertion_sort Nat0.le (3 :: 1 :: 2 :: [])` is `1 :: 2 :: 3 :: []`, and `List.maximum_of Nat0.le` of the same list is `Some 3`.
- **The laws of an order take its properties as premises.** For a `le` that is total and transitive, `List.sorting.sortedness` states `Sorted le (insertion_sort le l)`, and `List.maximum.bound` that every element may precede the maximum. `List.sorting.preservation.membership` and `List.sorting.preservation.length` hold of any `le`. For a transitive `le`, `List.sortedness.concatenation` states that `l ++ a :: m` is sorted when `l` and `m` are, every element of `l` before `a` and every element of `m` after it; `List.sortedness.mapping` states that `map f l` is sorted by `le` exactly when `l` is sorted by `le` read through `f`.
- **Lists are ordered lexicographically.** `List.compare cmp l m` goes by `cmp` on the elements, a proper prefix first: with `Nat0.compare`, `1 :: 2 :: []` comes before `1 :: 3 :: []`, and `1 :: []` before `1 :: 2 :: []`. `List.comparison.specification`, `List.comparison.antisymmetry` and `List.comparison.transitivity` hold for any `cmp` that is `Comparable`.
- **The laws are grouped by operation.** `List.concatenation.associativity` and `List.concatenation.identity` make `++` and `[]` a monoid, the instance `List_concat_monoid`; `List.length.additivity.over.concatenation` states `(|| l1 ++ l2 ||) = (|| l1 ||) + (|| l2 ||)`; `List.reversal.involution` states `reverse (reverse l) = l`; and `mapping`, `filtering`, `membership`, `quantification` and `reversal` each state how their operation meets `++`. A `catamorphism` law states its operation as a `List.fold_right`, as `List.mapping.catamorphism` does for `List.map`.
- **Induction:** `List.induction` is the eliminator, and a proof names its hypothesis in the branch: `match l with | Nil | Cons a (l' by IH) end per List.induction`.

---

## NonEmptyList

`NonEmptyList` has the ctors `NonEmptyList.One` and `NonEmptyList.Cons`, written `[a]` and `a :: x`: a value ends with an element where a list ends with `[]`, so none is empty. Its notations live in `jw_non_empty_list_scope`, under the key `%non_empty_list`.

- **The ends are total.** `NonEmptyList.head` and `NonEmptyList.last` return the element itself, with no `Option`: on `5 :: 6 :: [7]` they are `5` and `7`.
- **The length is a `Nat`**, the number type with no zero: `NonEmptyList.length (5 :: 6 :: [7])` is `3%n`.
- **Operations:** `x ++ y` is `NonEmptyList.concat`, beside `NonEmptyList.reverse`, `NonEmptyList.map` and the membership `NonEmptyList.Contains`, with the notations `List` has. `(1 :: [2]) ++ [3]` is `1 :: 2 :: [3]`.
- **The extrema are total too.** `NonEmptyList.maximum_of` and `NonEmptyList.minimum_of` take a test `le` as `List`'s do and return the element outright: `NonEmptyList.maximum_of Nat0.le (3 :: 1 :: [2])` is `3`.
- **Laws:** `NonEmptyList.concatenation.associativity`, `NonEmptyList.length.additivity.over.concatenation`, `NonEmptyList.membership.distributivity.over.concatenation`, `NonEmptyList.reversal.involution`, `NonEmptyList.mapping.identity` and `NonEmptyList.mapping.composition`; and, for a `le` that is total and transitive, `NonEmptyList.maximum.bound` and `NonEmptyList.minimum.bound`.
- **`NonEmptyList.convert.into.list` gives the same elements as a `List`**, and the `conversion` laws carry each operation to `List`'s: `NonEmptyList.conversion.distributivity.over.concatenation`, `NonEmptyList.conversion.length`, `NonEmptyList.conversion.membership`, and `NonEmptyList.conversion.maximum`, which states `List.maximum_of le (convert.into.list x) = Some (maximum_of le x)`, with `NonEmptyList.conversion.minimum` beside it.
- **Induction:** `match x with | One a | Cons a (x' by IH) end per NonEmptyList.induction`.

---

## Tree.Binary

`Tree.Binary` has the ctors `Tree.Binary.Leaf`, the tree that holds nothing, and `Tree.Binary.Node l a r`, the element `a` between the subtrees `l` and `r`. It has no notation. Below, `t` is the tree with `2` at the root, `1` on its left and `3` on its right, `Node (Node Leaf 1 Leaf) 2 (Node Leaf 3 Leaf)` with each ctor under its prefix.

- **`size` counts the elements and `height` the levels.** `Tree.Binary.size t` is `3` and `Tree.Binary.height t` is `2`; a leaf has `0` for both. `Tree.Binary.height.bound` states `height t <= size t`.
- **`convert.into.list` reads the tree in order:** the left subtree, the node's element, the right subtree. `Tree.Binary.convert.into.list t` is `1 :: 2 :: 3 :: []`.
- **`map` keeps the shape.** `Tree.Binary.map Nat0.inc t` holds `2`, `3` and `4` where `t` holds `1`, `2` and `3`. `Tree.Binary.mapping.identity` and `Tree.Binary.mapping.composition` are its two laws, and `Tree.Binary.mapping.preservation` states that the size and the height stay, and that a member `a` of `t` gives the member `f a` of `map f t`.
- **`mirror` exchanges the two subtrees of every node.** `Tree.Binary.mirror t` lists as `3 :: 2 :: 1 :: []`. `Tree.Binary.mirroring.involution` states `mirror (mirror t) = t`, and `Tree.Binary.mirroring.preservation` that the size, the height and the members stay.
- **Membership and the quantifiers are propositions:** `Tree.Binary.Contains a t`, `Tree.Binary.All P t` and `Tree.Binary.Any P t`, each read in the order of `convert.into.list`. `Tree.Binary.quantification.all.specification` and `Tree.Binary.quantification.any.specification` state both quantifiers through membership, and `Tree.Binary.quantification.all.monotonicity` carries `All` from a property to a weaker one.
- **`all` is the `Bool` test of `All`.** `Tree.Binary.all (Nat0.le 1) t` is `true`, and `Tree.Binary.all (Nat0.le 2) t` is `false`, since `1` fails it. `Tree.Binary.quantification.all.reflection` states `Assert (all p t) <-> All (fun a . Assert (p a)) t`.
- **The `conversion` laws carry each operation to `List`'s.** `Tree.Binary.conversion.size` states `(|| convert.into.list t ||) = size t`; `Tree.Binary.conversion.mapping` and `Tree.Binary.conversion.mirroring` state that `convert.into.list` turns `map` into `List.map` and `mirror` into `List.reverse`; `Tree.Binary.conversion.membership`, `Tree.Binary.conversion.all` and `Tree.Binary.conversion.any` state `Contains`, `All` and `Any` through `List`'s. Along them a statement about a tree moves to the list of its elements, and a `List` law comes back.
- **Two trees may hold the same elements and differ.** `Node Leaf 1 (Node Leaf 2 Leaf)` and `Node (Node Leaf 1 Leaf) 2 Leaf` both list as `1 :: 2 :: []` and are two values, so a statement about what a tree holds goes through `convert.into.list` or `Contains`, not through `=`.
- **Induction has one hypothesis per subtree:** `match t with | Leaf | Node (l by IHl) a (r by IHr) end per Tree.Binary.induction`.

---

## Tree.Bst

A search tree is a `Tree.Binary` whose elements stand in order: at every node, the left subtree holds what is below the node's element, and the right subtree what is above it. `Tree.Bst` adds no type. It holds that rule as the proposition `Tree.Bst.Ordered`, and the operations `Tree.Bst.contains`, `Tree.Bst.insert` and `Tree.Bst.remove`, which follow it. Below, `t` is the tree with `5` at the root, `2` on its left and `8` on its right, and the comparison is `Nat0.compare`.

- **The rule is a proposition.** `Tree.Bst.Ordered lt t` states, for every node, that each element of its left subtree is below its element and each element of its right subtree above it. `Tree.Binary.Leaf` is ordered, and so is `t`, which lists as `2 :: 5 :: 8 :: []`.
- **A search follows one path.** `Tree.Bst.contains cmp a t` compares `a` with the element of a node and goes to one subtree, never to both: `Tree.Bst.contains Nat0.compare 8 t` is `true`, and `Tree.Bst.contains Nat0.compare 3 t` is `false`. `Tree.Bst.search.specification` states that on an ordered tree the answer is the tree's membership, `contains cmp a t = true <-> Tree.Binary.Contains a t`.
- **`insert` puts an element at its place.** `Tree.Bst.insert Nat0.compare 3 t` puts `3` on the right of `2`, and the tree then lists as `2 :: 3 :: 5 :: 8 :: []`. An element the tree already holds is not added again: `Tree.Bst.insert Nat0.compare 5 t` is `t`. `Tree.Bst.insertion.membership` states `Contains b (insert cmp a t) <-> b = a \/ Contains b t`, and `Tree.Bst.insertion.preservation` that an ordered tree stays ordered.
- **A tree built by `insert` is ordered.** It starts from `Tree.Binary.Leaf` and every step keeps the rule: `5`, `8` and `3` inserted into a leaf, in that order, list as `3 :: 5 :: 8 :: []`.
- **`remove` takes an element out.** `Tree.Bst.remove Nat0.compare 5 t` puts `8`, the smallest element of the right subtree, at the root, and the tree then lists as `2 :: 8 :: []`; removing an element the tree does not hold changes nothing. `Tree.Bst.removal.membership` states, for an ordered tree, `Contains b (remove cmp a t) <-> Contains b t /\ ~ (b = a)`, and `Tree.Bst.removal.preservation` that the tree stays ordered.
- **`remove` is built from two operations.** `Tree.Bst.pop_minimum t` answers with the smallest element and the tree that is left, `Some` of the pair of `2` and the rest for `t`, and with `None` on a leaf; its laws are under `Tree.Bst.extraction`. `Tree.Bst.join l r` makes one tree of two where `l` lies wholly below `r`; its laws are under `Tree.Bst.joining`.
- **The comparison is an argument.** `contains`, `insert` and `remove` take `cmp`, as `List.compare` does, and their laws take `Comparable cmp lt` as a premise: `Tree.Bst.search.specification Nat0.comparable` is the law at `Nat0`. The laws that read only the transitivity of `lt`, `Tree.Bst.extraction.minimality` and `Tree.Bst.joining.preservation`, take that alone.
- **`is_ordered` is the `Bool` test of the rule.** `Tree.Bst.is_ordered Nat0.compare t` is `true`, and `Tree.Bst.is_ordered Nat0.compare (Tree.Binary.mirror t)` is `false`. For a `cmp` that is `Comparable cmp lt`, `Tree.Bst.order.reflection` states `Assert (is_ordered cmp t) <-> Ordered lt t`.
- **An ordered tree lists in increasing order.** `Tree.Bst.order.sortedness` states that on an ordered tree `Tree.Binary.convert.into.list t` is `List.Sorted (Comparable.lt cmp)`: every element comes before all that follow it.
- **The type does not hold the rule.** A `Tree.Binary` put together by hand need not be ordered, and on such a tree the laws say nothing: each one that needs the rule has `Tree.Bst.Ordered lt t` as a premise. `Tree.Binary.mirror` does not keep the rule either: `Tree.Bst.contains Nat0.compare 8 (Tree.Binary.mirror t)` is `false`.
- **The tree is not balanced.** `1`, `2` and `3` inserted in that order make a chain of height `3`, where `t`, with three elements too, has height `2`. A search in a chain may go through every element. `Tree.Avl`, below, keeps its trees balanced.

---

## Tree.Avl

An Tree.Avl tree is a search tree that keeps the heights of every node's two subtrees within one of each other, so that a path from the root stays short. `Tree.Avl` is a type of its own: each node stores the height of the subtree there, which a plain `Tree.Binary` has no place for. Below, the comparison is `Nat0.compare`, and `t` is the tree that `1`, `2` and `3` make when inserted into `Tree.Avl.Leaf` in that order: `Node (Node Leaf 1 Leaf 1) 2 (Node Leaf 3 Leaf 1) 2`, each ctor under its prefix.

- **A node stores its height, last.** `Tree.Avl.Node l a r h` holds the left subtree `l`, the element `a`, the right subtree `r` and the height `h`. `Tree.Avl.height t` reads it in one step, `2` for `t`, and `Tree.Avl.node l a r` builds a node with the right height. `Tree.Avl.convert.into.tree` drops the heights and gives the `Tree.Binary`, so `Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree t)` is `1 :: 2 :: 3 :: []`.
- **Three rules are propositions.** `Tree.Avl.Measured t` states that every stored height is one above the higher of the heights its two subtrees store; `Tree.Avl.measurement.specification` turns it into `height t = Tree.Binary.height (convert.into.tree t)`. `Tree.Avl.Balanced t` states that at every node the heights of the two subtrees are equal or one apart. `Tree.Avl.Ordered lt t` is `Tree.Bst.Ordered lt (convert.into.tree t)`.
- **`insert` rebalances on the way back up.** Where a subtree has grown two above its sibling, `Tree.Avl.balance` turns the node with `Tree.Avl.rotate.right` or `Tree.Avl.rotate.left`, a single or a double rotation. `t` comes from one single rotation, and `3`, `1` and `2` inserted in that order give the same tree from one double rotation. `1` to `7` inserted in order make a tree of height `3`, where `Tree.Bst.insert` makes a chain of height `7`.
- **A search follows one path.** `Tree.Avl.contains Nat0.compare 3 t` is `true`, and `Tree.Avl.contains Nat0.compare 4 t` is `false`. `Tree.Avl.search.specification` states that on an ordered tree the answer is the membership of `convert.into.tree t`.
- **`pop` takes the first element in order.** `Tree.Avl.pop t` is `Some` of the pair of `1` and the tree of `2` and `3`, and `None` on a leaf; on an ordered tree the first element is the smallest, by `Tree.Avl.extraction.minimality`. `Tree.Avl.join l r` makes one tree of two where `l` lies wholly below `r`: the first element of `r` goes between them, and the node is rebalanced.
- **`remove` rebalances as well.** `Tree.Avl.remove Nat0.compare 2 t` puts `3` at the root, over `1`. `1` to `7` inserted in order, then `1`, `3` and `2` removed, leave `4 :: 5 :: 6 :: 7 :: []` at height `3`: the last removal turns the root with a left rotation.
- **Each operation keeps each rule.** Under `insertion`, `extraction`, `joining` and `removal`, a `preservation` law states for each rule that the result keeps it: `Tree.Avl.insertion.preservation.balance` states `Measured t -> Balanced t -> Balanced (insert cmp a t)`, beside `.measurement` and `.order`. The `membership` laws state what the result holds, as `Tree.Bst`'s do, through `convert.into.tree`.
- **The height changes by one level at most.** `Tree.Avl.insertion.growth` states that `insert` leaves the height as it was or one higher, and `Tree.Avl.removal.shrinkage` and `Tree.Avl.extraction.shrinkage` that `remove` and `pop` leave it as it was or one lower.
- **The size follows the path of `contains`.** `contains`, `insert` and `remove` take the same path down, so the size laws need no rule: `Tree.Avl.insertion.size.growth` states that `insert cmp a t` has one element more than `t` when `contains cmp a t = false`, and `Tree.Avl.insertion.size.invariance` as many when it is `true`; `Tree.Avl.removal.size.shrinkage` and `Tree.Avl.removal.size.invariance` state the same of `remove`. The sizes are counted on `convert.into.tree`, with `Tree.Binary.size`.
- **The comparison is an argument.** `contains`, `insert` and `remove` take `cmp`, and their laws take `Comparable cmp lt` as a premise. The laws that read only the transitivity of `lt`, those of the rotations, of `balance`, of `pop` and of `join`, take that alone.
- **`is_valid` tests the three rules at once.** `Tree.Avl.is_measured`, `Tree.Avl.is_balanced` and `Tree.Avl.is_ordered` test one rule each as a `Bool`, and `Tree.Avl.is_valid` joins them. The `reflection` laws under `measurement`, `equilibrium`, `order` and `validity` state each test as its rule: `Tree.Avl.validity.reflection` states `Assert (is_valid cmp t) <-> Measured t /\ Balanced t /\ Ordered lt t` for a `Comparable cmp lt`. `Tree.Avl.is_valid Nat0.compare t` is `true`, and `Tree.Avl.is_measured (Tree.Avl.Node Tree.Avl.Leaf 1 Tree.Avl.Leaf 7)` is `false`.
- **`map` keeps the shape and the heights.** `Tree.Avl.map f t` applies `f` to every element: `Tree.Avl.map Nat0.inc t` is `Node (Node Leaf 2 Leaf 1) 3 (Node Leaf 4 Leaf 1) 2`. `balance`, the rotations, `pop` and `join` choose their branch by heights alone, so each takes the same branch on a tree and on its image, and the laws under `Tree.Avl.mapping.commutation` state that `map f` commutes with each of them and with `convert.into.tree`. `Tree.Avl.mapping.invariance.height` keeps the height, and the laws under `Tree.Avl.mapping.preservation` keep `Measured`, `Balanced`, the size and, in one direction, the membership. `Tree.Avl.mapping.composition` states `map g (map f t) = map (fun a . g (f a)) t`, and `Tree.Avl.mapping.extensionality` that two functions equal at every element map a tree alike.
- **The type does not hold the rules.** A tree put together by hand may store a wrong height, or be unbalanced or unordered, and on such a tree the laws say nothing: each one that needs a rule has it as a premise. A tree built from `Tree.Avl.Leaf` by `insert` and `remove` keeps all three. `Menge.Sorted` and `Map.Sorted`, below, carry their proof with the tree.
- **Induction has one hypothesis per subtree:** `match t with | Leaf | Node (l by IHl) a (r by IHr) h end per Tree.Avl.induction`.

---

## Menge.Sorted

`Menge` is the word Georg Cantor used for a set. The family takes it because `Set` is a keyword of Rocq, the sort of small types, and names no module.

A sorted set holds an AVL tree together with the proof that the tree passes `Tree.Avl.is_valid cmp`, so every value is measured, balanced and ordered, and its laws need none of those premises. The type is `Menge.Sorted cmp`, one type for each comparison: `Menge.Sorted Nat0.compare` is a set of numbers. Below, `s` is `Menge.Sorted.insert 2 (Menge.Sorted.insert 3 (Menge.Sorted.insert 1 (Menge.Sorted.empty Nat0.compare)))`.

- **The proof is a `Bool` check under `Assert`.** `Menge.Sorted.introduction t p` takes the tree `t` and a proof `p` of `Assert (Tree.Avl.is_valid cmp t)`, and `Menge.Sorted.convert.into.avl` gives the tree back. Any two proofs of `Assert b` are equal (`Assert.uniqueness`), so `Menge.Sorted.conversion.injectivity` states that two sets with the same tree are the same set: `Menge.Sorted.insert 1` applied twice to `Menge.Sorted.empty Nat0.compare` is `Menge.Sorted.insert 1` applied once.
- **`insert` and `remove` take the order as an instance.** Keeping the tree ordered needs `cmp` to decide a strict order, so both take `Comparable cmp lt`, which instance search finds: `Menge.Sorted.insert 3 s` finds `Nat0.comparable`, and so does `convert.from.list`, which inserts. `empty`, `contains`, `convert.into.list`, `size` and `fold` take none.
- **The laws state plain facts.** `Menge.Sorted.insertion.membership` states `contains b (insert a s) = true <-> b = a \/ contains b s = true`, `Menge.Sorted.removal.membership` states `contains b (remove a s) = true <-> contains b s = true /\ ~ (b = a)`, and `Menge.Sorted.emptiness` states `contains a (empty cmp) = false`.
- **The elements read in order.** `Menge.Sorted.convert.into.list s` is `1 :: 2 :: 3 :: []`, `Menge.Sorted.contains 3 s` is `true` and `Menge.Sorted.contains 4 s` is `false`. Removing `2` leaves `1 :: 3 :: []`, of `Menge.Sorted.size` `2`, and `Menge.Sorted.conversion.size` states `(|| convert.into.list s ||) = size s`.
- **The size counts each element once.** `Menge.Sorted.insertion.size.growth` states that `insert a s` has one element more when `contains a s = false`, and `Menge.Sorted.insertion.size.invariance` that it has as many when `contains a s = true`: `Menge.Sorted.size (Menge.Sorted.insert 2 s)` is `3`. `Menge.Sorted.removal.size.shrinkage` and `Menge.Sorted.removal.size.invariance` state the same of `remove`, one element fewer or as many.
- **A list becomes a set, and a set folds in order.** `Menge.Sorted.convert.from.list cmp l` inserts the elements of `l` from the left, an element that occurs twice held once: `3 :: 1 :: 3 :: 2 :: []` makes the set of `1 :: 2 :: 3 :: []`. `Menge.Sorted.conversion.list.membership` states that `contains a (convert.from.list cmp l) = true` exactly when `a` is in `l`, `Menge.Sorted.conversion.list.emptiness` that `[]` makes `empty cmp`, and `Menge.Sorted.conversion.list.appending` that the last element is inserted last. `Menge.Sorted.fold f z s` folds the elements in order with the accumulator first, as `List.fold_left` does: adding them from `0` gives `6`.

---

## Map.Sorted

A sorted map holds an AVL tree of pairs, each a key and its value, together with the proof that the tree of the keys passes `Tree.Avl.is_valid cmp`: no key occurs twice, and the keys stand in the order `cmp` decides. The type is `Map.Sorted cmp V`, one type for each comparison of the keys and each type of the values: `Map.Sorted Nat0.compare Bool` maps numbers to booleans. Below, `m` is `Map.Sorted.insert 2 false (Map.Sorted.insert 3 true (Map.Sorted.insert 1 true (Map.Sorted.insert 2 true (Map.Sorted.empty Nat0.compare))))`.

- **The proof is about the keys.** `Map.Sorted.introduction t p` takes the tree of pairs `t` and a proof `p` of `Assert (Tree.Avl.is_valid cmp (Tree.Avl.map Product.first t))`. The pairs are compared by their keys alone, so the proof is about the tree of the keys, which `Tree.Avl.map Product.first` gives. `Map.Sorted.order` reads off the proof that the keys of every map are ordered, and `Map.Sorted.conversion.injectivity` states that two maps with the same tree are the same map.
- **`insert` replaces the value of a key already present.** In `m`, the second `insert` of `2` puts `false` where `true` was: `Map.Sorted.convert.into.list m` is `(2, false)` between `(1, true)` and `(3, true)`, three pairs. `insert`, `remove` and `convert.from.list` take `Comparable cmp lt` as an instance, as those of `Menge.Sorted` do; `empty`, `find`, `contains`, `convert.into.list`, `size`, `keys`, `values`, `fold` and `map` take none.
- **A list of pairs becomes a map.** `Map.Sorted.convert.from.list cmp l` inserts the pairs of `l` from the left, so of two pairs with one key the later one stands: the list `(2, true) :: (1, false) :: (2, false) :: []` makes the map of `(1, false)` and `(2, false)`. `Map.Sorted.conversion.list.emptiness` states that `[]` makes `empty cmp`, `Map.Sorted.conversion.list.appending` that the last pair is inserted last, and `Map.Sorted.conversion.list.retrieval` and `Map.Sorted.conversion.list.independence` what `find` answers after it.
- **`find` answers an `Option`.** `Map.Sorted.find 2 m` is `Some false`, and `Map.Sorted.find 4 m` is `None`. `Map.Sorted.membership.specification` states that `contains k m` is `true` exactly when `find k m` is `Some` of a value: `Map.Sorted.contains 3 m` is `true`. `Map.Sorted.emptiness` states `find k (empty cmp) = None`.
- **The laws of `find` state plain facts.** `Map.Sorted.insertion.retrieval` states `find k (insert k v m) = Some v`, and `Map.Sorted.insertion.independence` that `insert k v` leaves `find j` as it was for every `j` other than `k`. `Map.Sorted.removal.absence` states `find k (remove k m) = None`, and `Map.Sorted.removal.independence` states for `remove` what `insertion.independence` states for `insert`. Removing `2` from `m` leaves `(1, true)` and `(3, true)`.
- **The size counts each key once.** `Map.Sorted.insertion.size.growth` states that `insert k v m` has one pair more when `contains k m = false`, and `Map.Sorted.insertion.size.invariance` that it has as many when `contains k m = true`. `Map.Sorted.removal.size.shrinkage` and `Map.Sorted.removal.size.invariance` state the same of `remove`. `Map.Sorted.size m` is `3`, and `Map.Sorted.conversion.size` states `(|| convert.into.list m ||) = size m`.
- **The pairs read in the order of their keys.** `Map.Sorted.conversion.order` states that `convert.into.list m` is `List.Sorted` by `Comparable.lt cmp` on the keys: every key comes before all that follow it.
- **Keys, values and a fold, in that order.** `Map.Sorted.keys m` is `1 :: 2 :: 3 :: []` and `Map.Sorted.values m` is `true :: false :: true :: []`. `Map.Sorted.fold f z m` applies `f` to each key and its value with the accumulator first, as `List.fold_left` does: adding the keys from `0` gives `6`. `Map.Sorted.keys.order` states that the keys are `List.Sorted` by `Comparable.lt cmp`, `Map.Sorted.keys.membership` that `contains k m = true` exactly when `k` is among the keys, and `Map.Sorted.keys.length` and `Map.Sorted.values.length` that both lists have `size m` elements.
- **`map` changes the values and keeps the keys.** `Map.Sorted.map Bool.negate m` holds `true` at `2`. `Map.Sorted.mapping.search` states `find k (map f m) = Option.map f (find k m)`, `Map.Sorted.mapping.keys` that `map f m` has the keys of `m`, `Map.Sorted.mapping.values` that its values are those of `m` with `f` applied, `List.map f (values m)`, and `Map.Sorted.mapping.size` that its size is that of `m`. The proof that the result is a map is `Map.Sorted.tree.mapping.validity`: a function on the values leaves the tree of the keys as it is, by `Map.Sorted.tree.mapping.projection`.
- **The walks are under `Map.Sorted.tree`.** `Map.Sorted.tree.insert`, `Map.Sorted.tree.remove` and `Map.Sorted.tree.find` work on the tree of pairs and compare the key with the first component at each node. `Map.Sorted.tree.insertion.projection` and `Map.Sorted.tree.removal.projection` state that the keys afterwards are what `Tree.Avl.insert` and `Tree.Avl.remove` make of the keys before, which carries the preservation laws of `Tree.Avl` over to the map. On a tree whose keys are ordered, `Map.Sorted.tree.search.specification`, `Map.Sorted.tree.insertion.membership` and `Map.Sorted.tree.removal.membership` state which pairs the tree holds.
- **Two maps are equal when their trees are.** `Map.Sorted.equivalent` compares the trees through a tester of the pairs, which the instance of `Product` builds from a tester of the keys and one of the values, and `Map.Sorted.discern` is its opposite. Two maps of the same pairs in trees of two shapes are two values, as two such sets are.

---

## Interfaces

Each interface is a class over a container `F : Type -> Type`, and `List`, `NonEmptyList` and `Tree.Binary` each have an instance of all three; `Tree.Avl`, `Menge.Sorted` and `Map.Sorted` have none, and reach `Tree.Binary`'s through `Tree.Avl.convert.into.tree`, a set after `Menge.Sorted.convert.into.avl` and a map after `Map.Sorted.convert.into.avl`. `Functor` has a section of its own after this one.

| Class | What it holds | `List` | `NonEmptyList` | `Tree.Binary` |
|:---|:---|:---|:---|:---|
| `Functor` | `Functor.map`, with the laws `Functor.identity` and `Functor.composition` | `List.map` | `NonEmptyList.map` | `Tree.Binary.map` |
| `Sized` | `Sized.cardinality`, a `Nat0` | `List.length` | `NonEmptyList.length`, as a `Nat0` | `Tree.Binary.size` |
| `Membership` | `Membership.Contains`, a proposition | `List.Contains` | `NonEmptyList.Contains` | `Tree.Binary.Contains` |

- **One name serves every container.** `Sized.cardinality (1 :: 2 :: 3 :: [])` and `Sized.cardinality t` are both `3`, and `Functor.map Nat0.inc` maps a list or a tree.
- **`Sized` derives emptiness.** `Sized.is_empty` and `Sized.is_not_empty` answer a `Bool`, and `Sized.emptiness.reflection` states `Assert (is_empty x) <-> cardinality x = Nat0.Zero`.
- **`Sized` and `Membership` state no law.** A count alone, or a relation alone, constrains nothing; a law that relates one of them to another operation is the container's own, as `List.length.additivity.over.concatenation` is.

---

## Functor

- **The problem.** One change is applied to every element of a container, whatever the container: add one to each number of a list, of a tree, of an `Option`. Each type has a `map` of its own. A function or a proof written once for all of them needs one name for it, and the laws that make "apply to every element" mean the same everywhere.
- **The class.** `Functor F`, for a container `F : Type -> Type`, has the operation `Functor.map : (A -> B) -> F A -> F B` and two laws. `Functor.identity` is `map (fun a . a) x = x`: a `map` that changes no element changes nothing. `Functor.composition` is `map g (map f x) = map (fun a . g (f a)) x`: two passes are one pass that makes both changes.
- **Instances.** `List_functor`, `NonEmptyList_functor` and `Tree_Binary_functor`. `Option_functor`, under which `Functor.map Nat0.inc (Some 1)` is `Some 2` and `None` stays `None`. `Product_functor` and `Coproduct_functor`, which map the second component of a pair and the right side of a coproduct. `Result_functor`, which maps the value of a result and leaves an error as it is.
- **In a proof.** `Functor.map Nat0.inc` maps a list, a tree or an `Option`, the instance found from its argument. `Functor.composition A B C f g x` is the second law for whichever container `x` is in, so a statement proved from it holds of all six.
- **What it does not say.** How many elements there are, or in which order. That `map` keeps the length of a list, or the size of a tree, is each container's own law: `List.mapping.preservation.length`, `Tree.Binary.mapping.preservation.size`.
