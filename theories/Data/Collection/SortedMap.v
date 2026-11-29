(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Base.Comparison.
From JW Require Import Data.Collection.AVL.
From JW Require Import Data.Collection.BinaryTree.
From JW Require Import Data.Collection.List.
From JW Require Import Data.Comparable.
From JW Require Import Data.Number.Nat0.
From JW Require Import Data.Option.
From JW Require Import Data.Product.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.

Local Unset Elimination Schemes.

(* A map from keys to values kept in the order [cmp] decides on the keys: an
 * AVL tree of pairs of a key and its value, together with the proof that
 * the tree of its keys passes [AVL.is_valid], so that no key occurs twice.
 *)
Module SortedMap. (* SortedMap *)

(* The proof is a [Bool] check under [Assert], whose proofs are all equal,
 * so two maps with the same tree are the same map.
 *)
Inductive T {K : Type} (cmp : K -> K -> Comparison) (V : Type) : Type :=
  | introduction
      : forall (t : AVL (Product K V)),
          Assert (AVL.is_valid cmp (AVL.map Product.first t)) -> T cmp V.

(* [K] and [cmp] are read off the proof, [V] off the tree. *)
Arguments introduction {K} {cmp} {V} t p.

Abbreviation SortedMap := T.

(* The walks on a tree of pairs, each comparing a key with the first
 * component at every node. Their laws come with them, since the operations
 * of [SortedMap] build their proofs from those laws.
 *)
Module tree. (* tree *)

(* [insert] walks the path that the comparison picks and puts the pair at
 * the leaf it ends on, rebalancing each node on the way back up. A pair
 * whose key the tree already holds replaces the pair there.
 *)
(* [forall {K : Type} {V : Type},
 *   (K -> K -> Comparison) -> K -> V -> AVL (Product K V) -> AVL (Product K V)]
 *)
Fixpoint insert {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K) (v : V)
  (t : AVL (Product K V)) : AVL (Product K V) :=
  match t with
  | AVL.Leaf         => AVL.node AVL.Leaf (Product.introduction k v) AVL.Leaf
  | AVL.Node l b r h =>
      match cmp k (Product.first b) with
      | Comparison.Lt => AVL.balance (insert cmp k v l) b r
      | Comparison.Eq => AVL.Node l (Product.introduction k v) r h
      | Comparison.Gt => AVL.balance l b (insert cmp k v r)
      end
  end.

(* [remove] walks the path that the comparison picks. Where it finds the
 * key, the node goes and its two subtrees are joined; each node on the way
 * back up is rebalanced.
 *)
(* [forall {K : Type} {V : Type},
 *   (K -> K -> Comparison) -> K -> AVL (Product K V) -> AVL (Product K V)]
 *)
Fixpoint remove {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K)
  (t : AVL (Product K V)) : AVL (Product K V) :=
  match t with
  | AVL.Leaf         => AVL.Leaf
  | AVL.Node l b r _ =>
      match cmp k (Product.first b) with
      | Comparison.Lt => AVL.balance (remove cmp k l) b r
      | Comparison.Eq => AVL.join l r
      | Comparison.Gt => AVL.balance l b (remove cmp k r)
      end
  end.

(* The value at the key, found on the one path the comparison picks. *)
(* [forall {K : Type} {V : Type}, (K -> K -> Comparison) -> K -> AVL (Product K V) -> Option V] *)
Fixpoint find {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K)
  (t : AVL (Product K V)) : Option V :=
  match t with
  | AVL.Leaf         => None
  | AVL.Node l b r _ =>
      match cmp k (Product.first b) with
      | Comparison.Lt => find cmp k l
      | Comparison.Eq => Some (Product.second b)
      | Comparison.Gt => find cmp k r
      end
  end.

Module insertion. (* tree.insertion *)

(* The keys of the tree after [insert] are the keys before with [AVL.insert]
 * applied. A replaced pair keeps the key it had, and [C] is what makes the
 * two keys equal.
 *)
(* tree.insertion.projection *)
Theorem projection
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : AVL (Product K V)),
        AVL.map Product.first (insert cmp k v t) = AVL.insert cmp k (AVL.map Product.first t).
Proof.
  intros K V cmp lt C k v t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per AVL.induction.
  - simpl insert in |- *.
    leibniz
      (AVL.mapping.commutation.construction
        Product.first AVL.Leaf (Product.introduction &k &v) AVL.Leaf)
      in |- *.
    simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (&cmp &k (Product.first &b)) with | | | end |- c.
    + leibniz
        (AVL.mapping.commutation.balancing Product.first (insert &cmp &k &v &l) &b &r), &IHl
        in |- *.
      quod idem est.
    + let proof e
        := modus aequans (Comparable.comparison.equality.specification &k (Product.first &b)), &c.
      simpl in |- *.
      leibniz &e in |- *.
      quod idem est.
    + leibniz
        (AVL.mapping.commutation.balancing Product.first &l &b (insert &cmp &k &v &r)), &IHr
        in |- *.
      quod idem est.
Qed.

(* tree.insertion.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (v : V) (t : AVL (Product K V)),
        Assert (AVL.is_valid cmp (AVL.map Product.first t)) ->
        Assert (AVL.is_valid cmp (AVL.map Product.first (insert cmp k v t))).
Proof.
  intros K V cmp lt C k v t p.
  leibniz (tree.insertion.projection &C &k &v &t) in |- *.
  let proof parts
    := Biconditional.forward.elimination
        (AVL.validity.reflection &C (AVL.map Product.first &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  ipso
    (Biconditional.backward.elimination
      (AVL.validity.reflection &C (AVL.insert &cmp &k (AVL.map Product.first &t)))
      (conjoin (AVL.insertion.preservation.measurement &cmp &k (AVL.map Product.first &t) &m),
        (conjoin (AVL.insertion.preservation.balance &cmp &k (AVL.map Product.first &t) &m &b),
          (AVL.insertion.preservation.order &C &k (AVL.map Product.first &t) &o)))).
Qed.

End insertion. (* tree.insertion *)

Module removal. (* tree.removal *)

(* tree.removal.projection *)
Theorem projection
  : forall {K : Type} {V : Type} (cmp : K -> K -> Comparison) (k : K) (t : AVL (Product K V)),
      AVL.map Product.first (remove cmp k t) = AVL.remove cmp k (AVL.map Product.first t).
Proof.
  intros K V cmp k t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) h end per AVL.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (&cmp &k (Product.first &b)) with | | | end.
    + leibniz
        (AVL.mapping.commutation.balancing Product.first (remove &cmp &k &l) &b &r), &IHl
        in |- *.
      quod idem est.
    + ipso (AVL.mapping.commutation.joining Product.first &l &r).
    + leibniz
        (AVL.mapping.commutation.balancing Product.first &l &b (remove &cmp &k &r)), &IHr
        in |- *.
      quod idem est.
Qed.

(* tree.removal.validity *)
Theorem validity
  : forall {K : Type} {V : Type} {cmp : K -> K -> Comparison} {lt : K -> K -> Prop},
      Comparable cmp lt ->
      forall (k : K) (t : AVL (Product K V)),
        Assert (AVL.is_valid cmp (AVL.map Product.first t)) ->
        Assert (AVL.is_valid cmp (AVL.map Product.first (remove cmp k t))).
Proof.
  intros K V cmp lt C k t p.
  leibniz (tree.removal.projection &cmp &k &t) in |- *.
  let proof parts
    := Biconditional.forward.elimination
        (AVL.validity.reflection &C (AVL.map Product.first &t)) &p.
  match &parts with | m rest end.
  match &rest with | b o end.
  ipso
    (Biconditional.backward.elimination
      (AVL.validity.reflection &C (AVL.remove &cmp &k (AVL.map Product.first &t)))
      (conjoin (AVL.removal.preservation.measurement &cmp &k (AVL.map Product.first &t) &m),
        (conjoin (AVL.removal.preservation.balance &cmp &k (AVL.map Product.first &t) &m &b),
          (AVL.removal.preservation.order &C &k (AVL.map Product.first &t) &o)))).
Qed.

End removal. (* tree.removal *)

End tree. (* tree *)

Module convert. (* convert *)

Module into. (* convert.into *)

(* The tree inside. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type},
 *   SortedMap cmp V -> AVL (Product K V)]
 *)
Definition avl := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : SortedMap cmp V) .
  match m with
  | SortedMap.introduction t _ => t
  end.

(* The pairs in the order of their keys. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type},
 *   SortedMap cmp V -> List (Product K V)]
 *)
Definition list := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : SortedMap cmp V) .
  BinaryTree.convert.into.list (AVL.convert.into.tree (convert.into.avl m)).

End into. (* convert.into *)

End convert. (* convert *)

(* The map with no key. The check computes to [true] on a leaf, so
 * [Verum]'s proof [I] is its proof.
 *)
(* [forall {K : Type} (cmp : K -> K -> Comparison) {V : Type}, SortedMap cmp V] *)
Definition empty := fun {K : Type} (cmp : K -> K -> Comparison) {V : Type} .
  @SortedMap.introduction K cmp V AVL.Leaf I.

(* [tree.insert], with the proof from [tree.insertion.validity]. Keeping the
 * order needs [cmp] to decide a strict order, so [insert] takes that fact as
 * an instance.
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Comparable cmp lt -> K -> V -> SortedMap cmp V -> SortedMap cmp V]
 *)
Definition insert
  := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (v : V) (m : SortedMap cmp V) .
  match m with
  | SortedMap.introduction t p =>
      SortedMap.introduction (tree.insert cmp k v t) (tree.insertion.validity C k v t p)
  end.

(* [tree.remove], with the proof from [tree.removal.validity]; it takes the
 * fact that [cmp] decides a strict order as [insert] does.
 *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop},
 *   Comparable cmp lt -> K -> SortedMap cmp V -> SortedMap cmp V]
 *)
Definition remove
  := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} {lt : K -> K -> Prop}
      {C : Comparable cmp lt} (k : K) (m : SortedMap cmp V) .
  match m with
  | SortedMap.introduction t p =>
      SortedMap.introduction (tree.remove cmp k t) (tree.removal.validity C k t p)
  end.

(* The search of [tree.find] on the tree inside; it needs no proof. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, K -> SortedMap cmp V -> Option V] *)
Definition find := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (k : K)
                    (m : SortedMap cmp V) .
  tree.find cmp k (convert.into.avl m).

(* Whether [find] finds a value at the key. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, K -> SortedMap cmp V -> Bool] *)
Definition contains := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (k : K)
                        (m : SortedMap cmp V) .
  match find k m with
  | None   => false
  | Some _ => true
  end.

(* The number of keys. *)
(* [forall {K : Type} {cmp : K -> K -> Comparison} {V : Type}, SortedMap cmp V -> Nat0] *)
Definition size := fun {K : Type} {cmp : K -> K -> Comparison} {V : Type} (m : SortedMap cmp V) .
  BinaryTree.size (AVL.convert.into.tree (convert.into.avl m)).

End SortedMap. (* SortedMap *)

Abbreviation SortedMap := SortedMap.T.
