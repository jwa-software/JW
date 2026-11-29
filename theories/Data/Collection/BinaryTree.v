(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Data.Assert.
From JW Require Import Data.Base.Bool.
From JW Require Import Data.Collection.List.
From JW Require Import Data.Collection.Membership.
From JW Require Import Data.Collection.Sized.
From JW Require Import Data.Comparable.
From JW Require Import Data.Discernible.
From JW Require Import Data.Functor.
From JW Require Import Data.Number.Nat.
From JW Require Import Data.Number.Nat0.
From JW Require Import Tactics.Modus.
From JW Require Import Tactics.Witness.

Local Unset Elimination Schemes.

Module BinaryTree. (* BinaryTree *)

(* A binary tree is a leaf, which holds nothing, or a node: one element
 * between a left and a right subtree.
 *)
Inductive T (A : Type) : Type :=
  | Leaf : T A
  | Node : T A -> A -> T A -> T A.

(* [A] is inferred from the element or, for [Leaf], from the expected type;
 * a use that has neither needs [@Leaf A].
 *)
Arguments Leaf {A}.
Arguments Node {A} l a r.

Abbreviation BinaryTree := T.

(* [Nat0]'s scope is opened for the [++] and [+] of [size] and [height],
 * [List]'s for the [[]], [::] and [++] of [convert.into.list].
 *)
Local Open Scope jw_nat0_scope.
Local Open Scope jw_list_scope.

(* The eliminator that [match ... per] takes, written out. A node has two
 * subtrees, so its step takes two hypotheses, each stated right after the
 * subtree it is about.
 *)
Definition induction
  : forall (A : Type) (P : BinaryTree A -> Prop),
      P Leaf ->
      (forall (l : BinaryTree A), P l ->
        forall (a : A) (r : BinaryTree A), P r -> P (Node l a r)) ->
      (forall (t : BinaryTree A), P t)
  := fun (A : Type) (P : BinaryTree A -> Prop) (base : P Leaf)
      (step : forall (l : BinaryTree A), P l ->
        forall (a : A) (r : BinaryTree A), P r -> P (Node l a r)) .
      fix go (t : BinaryTree A) : P t :=
        match t with
        | Leaf       => base
        | Node l a r => step l (go l) a r (go r)
        end.

(* [size] counts the elements, so a leaf counts for nothing. *)
(* [forall {A : Type}, BinaryTree A -> Nat0] *)
Fixpoint size {A : Type} (t : BinaryTree A) : Nat0 :=
  match t with
  | Leaf       => Nat0.Zero
  | Node l _ r => ++ (size l + size r)
  end.

(* The height of a leaf is zero, so a tree of one element has height one. *)
(* [forall {A : Type}, BinaryTree A -> Nat0] *)
Fixpoint height {A : Type} (t : BinaryTree A) : Nat0 :=
  match t with
  | Leaf       => Nat0.Zero
  | Node l _ r => ++ (Nat0.max (height l) (height r))
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The elements in order: those of the left subtree, then the node's own,
 * then those of the right subtree.
 *)
(* [forall {A : Type}, BinaryTree A -> List A] *)
Fixpoint list {A : Type} (t : BinaryTree A) : List A :=
  match t with
  | Leaf       => []
  | Node l a r => list l ++ a :: list r
  end.

End into. (* convert.into *)

End convert. (* convert *)

(* [map] applies [f] to every element and keeps the shape. *)
(* [forall {A : Type} {B : Type}, (A -> B) -> BinaryTree A -> BinaryTree B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) (t : BinaryTree A)
  : BinaryTree B :=
  match t with
  | Leaf       => Leaf
  | Node l a r => Node (map f l) (f a) (map f r)
  end.

(* [mirror] exchanges the two subtrees of every node. *)
(* [forall {A : Type}, BinaryTree A -> BinaryTree A] *)
Fixpoint mirror {A : Type} (t : BinaryTree A) : BinaryTree A :=
  match t with
  | Leaf       => Leaf
  | Node l a r => Node (mirror r) a (mirror l)
  end.

(* Membership, defined by recursion into [Prop]: a leaf has no member, and
 * a member of a node is one of the left subtree, the element itself, or
 * one of the right subtree, in the order [convert.into.list] gives.
 *)
(* [forall {A : Type}, A -> BinaryTree A -> Prop] *)
Fixpoint Contains {A : Type} (a : A) (t : BinaryTree A) : Prop :=
  match t with
  | Leaf       => Falsum
  | Node l b r => Contains a l \/ a = b \/ Contains a r
  end.

(* [All P] holds when every element satisfies [P], [Any P] when some
 * element does. Both recurse into [Prop] as [Contains] does: a leaf gives
 * the neutral proposition, a node a conjunction or a disjunction.
 *)

(* [forall {A : Type}, (A -> Prop) -> BinaryTree A -> Prop] *)
Fixpoint All {A : Type} (P : A -> Prop) (t : BinaryTree A) : Prop :=
  match t with
  | Leaf       => Verum
  | Node l a r => All P l /\ P a /\ All P r
  end.

(* [forall {A : Type}, (A -> Prop) -> BinaryTree A -> Prop] *)
Fixpoint Any {A : Type} (P : A -> Prop) (t : BinaryTree A) : Prop :=
  match t with
  | Leaf       => Falsum
  | Node l a r => Any P l \/ P a \/ Any P r
  end.

(* The test that every element passes [p], answered as a [Bool]. *)
(* [forall {A : Type}, (A -> Bool) -> BinaryTree A -> Bool] *)
Fixpoint all {A : Type} (p : A -> Bool) (t : BinaryTree A) : Bool :=
  match t with
  | Leaf       => true
  | Node l a r => Bool.and (all p l) (Bool.and (p a) (all p r))
  end.

(* The same shape, and [tester] passes the two elements at each node.
 * [tester] is bound outside the [fix], so the recursion carries the two
 * trees only.
 *)
(* [forall {A : Type}, (A -> A -> Bool) -> BinaryTree A -> BinaryTree A -> Bool] *)
Definition test := fun {A : Type} (tester : A -> A -> Bool) .
  fix go (t : BinaryTree A) (u : BinaryTree A) : Bool :=
    match t, u with
    | Leaf,         Leaf         => true
    | Node l1 a1 r1, Node l2 a2 r2 => (go l1 l2 && (tester a1 a2 && go r1 r2))%bool
    | _,            _            => false
    end.

(* [forall {A : Type}, BinaryTree A -> BinaryTree A -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [forall {A : Type}, BinaryTree A -> BinaryTree A -> Bool] *)
Abbreviation discern := Discernible.discern.

Module height. (* height *)

(* A path from the root passes one element at each level, so no tree is
 * taller than it has elements.
 *)
(* height.bound *)
Theorem bound
  : forall {A : Type} (t : BinaryTree A), height t <= size t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    ipso (Comparable.order.reflexivity Nat0.Zero).
  - simpl in |- *.
    lemma leftward : height &l <= size &l + size &r.
    {
      lemma summand : size &l <= size &l + size &r.
      {
        leibniz (Nat0.addition.commutativity (size &l) (size &r)) in |- *.
        ipso (Nat0.addition.right.order.extensivity (size &r) (size &l)).
      }
      ipso (Comparable.order.transitivity (height &l) (size &l) (size &l + size &r) &IHl &summand).
    }
    lemma rightward : height &r <= size &l + size &r.
    {
      let proof summand := Nat0.addition.right.order.extensivity (size &l) (size &r).
      ipso (Comparable.order.transitivity (height &r) (size &r) (size &l + size &r) &IHr &summand).
    }
    let proof together :=
      Comparable.maximum.universality
        (size &l + size &r) (height &l) (height &r) &leftward &rightward.
    leibniz (Nat0.increment.specification (Nat0.max (height &l) (height &r))) in |- *.
    leibniz (Nat0.increment.specification (size &l + size &r)) in |- *.
    ipso
      (Nat0.addition.order.monotonicity
        Nat.One (Nat0.max (height &l) (height &r)) (size &l + size &r) &together).
Qed.

End height. (* height *)

Module mapping. (* mapping *)

(* mapping.identity *)
Theorem identity
  : forall (A : Type) (t : BinaryTree A), map (fun (a : A) . a) t = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* mapping.composition *)
Theorem composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (t : BinaryTree A),
      map g (map f t) = map (fun (a : A) . g (f a)) t.
Proof.
  intros A B C f g t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

Module preservation. (* mapping.preservation *)

(* mapping.preservation.size *)
Theorem size
  : forall {A : Type} {B : Type} (f : A -> B) (t : BinaryTree A),
      size (map f t) = size t.
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* mapping.preservation.height *)
Theorem height
  : forall {A : Type} {B : Type} (f : A -> B) (t : BinaryTree A),
      height (map f t) = height t.
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

(* One direction only: where [f] sends two elements to one, [f a] is a
 * member of [map f t] through either of them.
 *)
(* mapping.preservation.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (f : A -> B) (a : A) (t : BinaryTree A),
      Contains a t -> Contains (f a) (map f t).
Proof.
  intros A B f a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    intro h.
    ipso &h.
  - simpl in |- *.
    intro h.
    match &h with | m | h' end.
    + modus ponens &IHl, &m |- m'.
      ipso (disjoin &m', _).
    + match &h' with | e | m end.
      * lemma facto : &f &a = &f &b.
        {
          leibniz &e in |- *.
          quod idem est.
        }
        ipso (disjoin _, (disjoin &facto, _)).
      * modus ponens &IHr, &m |- m'.
        ipso (disjoin _, (disjoin _, &m')).
Qed.

End preservation. (* mapping.preservation *)

End mapping. (* mapping *)

Module mirroring. (* mirroring *)

(* mirroring.involution *)
Theorem involution
  : forall {A : Type} (t : BinaryTree A), mirror (mirror t) = t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    quod idem est.
Qed.

Module preservation. (* mirroring.preservation *)

(* mirroring.preservation.size *)
Theorem size
  : forall {A : Type} (t : BinaryTree A), size (mirror t) = size t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (Nat0.addition.commutativity (size &r) (size &l)) in |- *.
    quod idem est.
Qed.

(* mirroring.preservation.height *)
Theorem height
  : forall {A : Type} (t : BinaryTree A), height (mirror t) = height t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (Comparable.maximum.commutativity (height &r) (height &l)) in |- *.
    quod idem est.
Qed.

(* mirroring.preservation.membership *)
Theorem membership
  : forall {A : Type} (a : A) (t : BinaryTree A),
      Contains a (mirror t) <-> Contains a t.
Proof.
  intros A a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match &h with | m | h' end.
      * modus aequans &IHr, &m |- m'.
        ipso (disjoin _, (disjoin _, &m')).
      * match &h' with | e | m end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- modus aequans &IHl, &m |- m'.
          ipso (disjoin &m', _).
    + intro h.
      match &h with | m | h' end.
      * modus aequans &IHl, &m |- m'.
        ipso (disjoin _, (disjoin _, &m')).
      * match &h' with | e | m end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- modus aequans &IHr, &m |- m'.
          ipso (disjoin &m', _).
Qed.

End preservation. (* mirroring.preservation *)

End mirroring. (* mirroring *)

Module conversion. (* conversion *)

(* [convert.into.list] carries the tree's operations to [List]'s, and the laws below
 * say so one operation at a time: along them a statement about a tree
 * moves to the list of its elements, and a [List] law comes back.
 *)

(* conversion.size *)
Theorem size
  : forall {A : Type} (t : BinaryTree A), (|| convert.into.list t ||) = size t.
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (List.length.additivity.over.concatenation (convert.into.list &l) (&a :: convert.into.list &r))
      in |- *.
    simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (Nat0.increment.specification (size &r)) in |- *.
    leibniz (Nat0.increment.specification (size &l + size &r)) in |- *.
    leibniz (Nat0.addition.left.commutativity (size &l) Nat.One (size &r)) in |- *.
    quod idem est.
Qed.

(* conversion.mapping *)
Theorem mapping
  : forall {A : Type} {B : Type} (f : A -> B) (t : BinaryTree A),
      convert.into.list (map f t) = List.map f (convert.into.list t).
Proof.
  intros A B f t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (List.mapping.distributivity.over.concatenation &f (convert.into.list &l) (&a :: convert.into.list &r))
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* conversion.mirroring *)
Theorem mirroring
  : forall {A : Type} (t : BinaryTree A),
      convert.into.list (mirror t) = List.reverse (convert.into.list t).
Proof.
  intros A t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IHl, &IHr in |- *.
    leibniz (List.reversal.antidistributivity.over.concatenation (convert.into.list &l) (&a :: convert.into.list &r))
      in |- *.
    simpl in |- *.
    simpl List.append in |- *.
    leibniz
      (List.concatenation.associativity
        (List.reverse (convert.into.list &r)) (&a :: []) (List.reverse (convert.into.list &l)))
      in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* conversion.membership *)
Theorem membership
  : forall {A : Type} (a : A) (t : BinaryTree A),
      Contains a t <-> List.Contains a (convert.into.list t).
Proof.
  intros A a t.
  match &t with | Leaf | Node (l by IHl) b (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    let proof split
      : List.Contains &a (convert.into.list &l ++ &b :: convert.into.list &r)
        <-> List.Contains &a (convert.into.list &l) \/ &a = &b \/ List.Contains &a (convert.into.list &r)
      := List.membership.distributivity.over.concatenation &a (convert.into.list &l) (&b :: convert.into.list &r).
    divide et impera.
    + intro h.
      lemma facto
        : List.Contains &a (convert.into.list &l) \/ &a = &b \/ List.Contains &a (convert.into.list &r).
      {
        match &h with | m | h' end.
        - modus aequans &IHl, &m |- m'.
          ipso (disjoin &m', _).
        - match &h' with | e | m end.
          + ipso (disjoin _, (disjoin &e, _)).
          + modus aequans &IHr, &m |- m'.
            ipso (disjoin _, (disjoin _, &m')).
      }
      ipso (modus aequans &split, &facto).
    + intro h.
      modus aequans &split, &h |- d.
      match &d with | m | d' end.
      * modus aequans &IHl, &m |- m'.
        ipso (disjoin &m', _).
      * match &d' with | e | m end.
        -- ipso (disjoin _, (disjoin &e, _)).
        -- modus aequans &IHr, &m |- m'.
          ipso (disjoin _, (disjoin _, &m')).
Qed.

(* conversion.all *)
Theorem all
  : forall {A : Type} (P : A -> Prop) (t : BinaryTree A),
      All P t <-> List.All P (convert.into.list t).
Proof.
  intros A P t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    let proof split
      : List.All &P (convert.into.list &l ++ &a :: convert.into.list &r)
        <-> List.All &P (convert.into.list &l) /\ &P &a /\ List.All &P (convert.into.list &r)
      := List.quantification.all.distributivity.over.concatenation
        &P (convert.into.list &l) (&a :: convert.into.list &r).
    divide et impera.
    + intro h.
      match &h with | hl h' end.
      match &h' with | pa hr end.
      modus aequans &IHl, &hl |- hl'.
      modus aequans &IHr, &hr |- hr'.
      ipso (modus aequans &split, (conjoin &hl', (conjoin &pa, &hr'))).
    + intro h.
      modus aequans &split, &h |- c.
      match &c with | hl c' end.
      match &c' with | pa hr end.
      modus aequans &IHl, &hl |- hl'.
      modus aequans &IHr, &hr |- hr'.
      ipso (conjoin &hl', (conjoin &pa, &hr')).
Qed.

(* conversion.any *)
Theorem any
  : forall {A : Type} (P : A -> Prop) (t : BinaryTree A),
      Any P t <-> List.Any P (convert.into.list t).
Proof.
  intros A P t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso &h.
    + intro h.
      ipso &h.
  - simpl in |- *.
    let proof split
      : List.Any &P (convert.into.list &l ++ &a :: convert.into.list &r)
        <-> List.Any &P (convert.into.list &l) \/ &P &a \/ List.Any &P (convert.into.list &r)
      := List.quantification.any.distributivity.over.concatenation
        &P (convert.into.list &l) (&a :: convert.into.list &r).
    divide et impera.
    + intro h.
      lemma facto
        : List.Any &P (convert.into.list &l) \/ &P &a \/ List.Any &P (convert.into.list &r).
      {
        match &h with | m | h' end.
        - modus aequans &IHl, &m |- m'.
          ipso (disjoin &m', _).
        - match &h' with | pa | m end.
          + ipso (disjoin _, (disjoin &pa, _)).
          + modus aequans &IHr, &m |- m'.
            ipso (disjoin _, (disjoin _, &m')).
      }
      ipso (modus aequans &split, &facto).
    + intro h.
      modus aequans &split, &h |- d.
      match &d with | m | d' end.
      * modus aequans &IHl, &m |- m'.
        ipso (disjoin &m', _).
      * match &d' with | pa | m end.
        -- ipso (disjoin _, (disjoin &pa, _)).
        -- modus aequans &IHr, &m |- m'.
          ipso (disjoin _, (disjoin _, &m')).
Qed.

End conversion. (* conversion *)

Module quantification. (* quantification *)

(* Each quantifier, stated through membership. Both laws come back from
 * [List]'s along [conversion], so neither is an induction of its own.
 *)

Module all. (* quantification.all *)

(* quantification.all.specification *)
Theorem specification
  : forall {A : Type} (P : A -> Prop) (t : BinaryTree A),
      All P t <-> (forall (a : A), Contains a t -> P a).
Proof.
  intros A P t.
  let proof listed := conversion.all &P &t.
  let proof each := List.quantification.all.specification &P (convert.into.list &t).
  divide et impera.
  - intros h a m.
    modus aequans &listed, &h |- h'.
    modus aequans &each, &h' |- every.
    modus aequans (conversion.membership &a &t), &m |- m'.
    ipso (&every &a &m').
  - intro h.
    lemma every : forall (a : &A), List.Contains a (convert.into.list &t) -> &P a.
    {
      intros a m'.
      modus aequans (conversion.membership &a &t), &m' |- m.
      ipso (&h &a &m).
    }
    modus aequans &each, &every |- h'.
    ipso (modus aequans &listed, &h').
Qed.

(* quantification.all.monotonicity *)
Theorem monotonicity
  : forall {A : Type} {P : A -> Prop} {Q : A -> Prop} {t : BinaryTree A},
      (forall (a : A), P a -> Q a) -> All P t -> All Q t.
Proof.
  intros A P Q t weaker h.
  modus aequans (quantification.all.specification &P &t), &h |- each.
  lemma every : forall (a : &A), Contains a &t -> &Q a.
  {
    intros a m.
    ipso (&weaker &a (&each &a &m)).
  }
  ipso (modus aequans (quantification.all.specification &Q &t), &every).
Qed.

(* quantification.all.reflection *)
Theorem reflection
  : forall {A : Type} (p : A -> Bool) (t : BinaryTree A),
      Assert (all p t) <-> All (fun (a : A) . Assert (p a)) t.
Proof.
  intros A p t.
  match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
  - simpl in |- *.
    ipso (Biconditional.reflexivity _).
  - let proof c1 := Assert.conjunction (all &p &l) (Bool.and (&p &a) (all &p &r)).
    let proof c2 := Assert.conjunction (&p &a) (all &p &r).
    divide et impera.
    + intro h.
      modus aequans &c1, &h |- h1.
      match &h1 with | hl h' end.
      modus aequans &c2, &h' |- h2.
      match &h2 with | ha hr end.
      ipso (conjoin (modus aequans &IHl, &hl), (conjoin &ha, (modus aequans &IHr, &hr))).
    + intro h.
      match &h with | hl h' end.
      match &h' with | ha hr end.
      modus aequans &IHl, &hl |- al.
      modus aequans &IHr, &hr |- ar.
      modus aequans &c2, (conjoin &ha, &ar) |- h2.
      ipso (modus aequans &c1, (conjoin &al, &h2)).
Qed.

End all. (* quantification.all *)

Module any. (* quantification.any *)

(* quantification.any.specification *)
Theorem specification
  : forall {A : Type} (P : A -> Prop) (t : BinaryTree A),
      Any P t <-> (forsome (a : A), Contains a t /\ P a).
Proof.
  intros A P t.
  let proof listed := conversion.any &P &t.
  let proof one := List.quantification.any.specification &P (convert.into.list &t).
  divide et impera.
  - intro h.
    modus aequans &listed, &h |- h'.
    modus aequans &one, &h' |- found.
    match &found with | a both end.
    match &both with | m' pa end.
    modus aequans (conversion.membership &a &t), &m' |- m.
    exists &a.
    ipso (conjoin &m, &pa).
  - intro h.
    match &h with | a both end.
    match &both with | m pa end.
    modus aequans (conversion.membership &a &t), &m |- m'.
    lemma found : forsome (b : &A), List.Contains b (convert.into.list &t) /\ &P b.
    {
      exists &a.
      ipso (conjoin &m', &pa).
    }
    modus aequans &one, &found |- h'.
    ipso (modus aequans &listed, &h').
Qed.

End any. (* quantification.any *)

End quantification. (* quantification *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall {A : Type} (tester : A -> A -> Bool),
      Discernible tester ->
      forall (t : BinaryTree A) (u : BinaryTree A), test tester t u = true <-> t = u.
Proof.
  intros A tester D t u.
  divide et impera.
  - extro &u.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
    + intros u e.
      match &u with | | l2 a2 r2 end.
      * quod idem est.
      * simpl in &e.
        ex &e quodlibet.
    + intros u e.
      match &u with | | l2 a2 r2 end.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s1.
        match &s1 with | el rest end.
        modus aequans (Bool.conjunction.truth.specification _ _), &rest |- s2.
        match &s2 with | ea er end.
        let proof ra : tester &a &a2 = true <-> &a = &a2 := Discernible.reflection &a &a2.
        leibniz (&IHl &l2 &el), (modus aequans &ra, &ea), (&IHr &r2 &er) in |- *.
        quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &t with | Leaf | Node (l by IHl) a (r by IHr) end per BinaryTree.induction.
    + simpl in |- *.
      quod idem est.
    + let proof ra : tester &a &a = true <-> &a = &a := Discernible.reflection &a &a.
      let proof ta := modus aequans &ra, (Identity.reflexivity &a).
      let proof right_part := conjoin &ta, &IHr.
      modus aequans
        (Bool.conjunction.truth.specification (&tester &a &a) (test &tester &r &r)),
        &right_part |- right_test.
      let proof both_parts := conjoin &IHl, &right_test.
      modus aequans
        (Bool.conjunction.truth.specification
          (test &tester &l &l) (Bool.and (&tester &a &a) (test &tester &r &r))),
        &both_parts |- whole.
      ipso &whole.
Qed.

End test. (* test *)

(* A tree tells its values apart when its elements do. *)
Instance discernible
  : forall {A : Type} {tester : A -> A -> Bool},
      Discernible tester -> Discernible (test tester) :=
  fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester) .
    ({| Discernible.reflection := test.reflection tester D |}).

End BinaryTree. (* BinaryTree *)

Abbreviation BinaryTree := BinaryTree.T.

Existing Instance BinaryTree.discernible.

Instance BinaryTree_functor
  : Functor BinaryTree :=
  {| Functor.map := fun (A : Type) (B : Type) . BinaryTree.map
   ; Functor.identity := BinaryTree.mapping.identity
   ; Functor.composition := BinaryTree.mapping.composition |}.

Instance BinaryTree_sized
  : Sized BinaryTree :=
  {| Sized.cardinality := @BinaryTree.size |}.

Instance BinaryTree_membership
  : Membership BinaryTree :=
  {| Membership.Contains := @BinaryTree.Contains |}.
