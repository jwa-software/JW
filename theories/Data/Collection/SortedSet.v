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
From JW Require Import Data.Discernible.
From JW Require Import Data.Number.Nat0.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.

Local Unset Elimination Schemes.

(* A set of elements kept in the order [cmp] decides: an AVL tree together
 * with the proof that it passes [AVL.is_valid], so that every value of the
 * type is measured, balanced and ordered, and no law needs those premises.
 *)
Module SortedSet. (* SortedSet *)

(* The proof is a [Bool] check under [Assert], whose proofs are all equal,
 * so two sets with the same tree are the same set.
 *)
Inductive T {A : Type} (cmp : A -> A -> Comparison) : Type :=
  | introduction : forall (t : AVL A), Assert (AVL.is_valid cmp t) -> T cmp.

(* [A] and [cmp] are read off the tree and the proof. *)
Arguments introduction {A} {cmp} t p.

Abbreviation SortedSet := T.

(* The set with no element. The check computes to [true] on a leaf, so
 * [Verum]'s proof [I] is its proof.
 *)
(* [forall {A : Type}, (A -> A -> Comparison) -> SortedSet cmp] *)
Definition empty := fun {A : Type} (cmp : A -> A -> Comparison) .
  @SortedSet.introduction A cmp AVL.Leaf I.

(* [AVL.insert], with the proof rebuilt from the three [preservation] laws
 * of [AVL.insertion]. Keeping the order needs [cmp] to decide a strict
 * order, so [insert] takes that fact as an instance.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> A -> SortedSet cmp -> SortedSet cmp]
 *)
Definition insert
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : SortedSet cmp) .
  match s with
  | SortedSet.introduction t p =>
      SortedSet.introduction
        (AVL.insert cmp a t)
        (Biconditional.backward.elimination
          (AVL.validity.reflection C (AVL.insert cmp a t))
          (match Biconditional.forward.elimination (AVL.validity.reflection C t) p with
            | Conjunction.introduction m (Conjunction.introduction b o) =>
              conjoin (AVL.insertion.preservation.measurement cmp a t m),
                (conjoin (AVL.insertion.preservation.balance cmp a t m b),
                  (AVL.insertion.preservation.order C a t o))
            end))
  end.

(* [AVL.remove], with the proof rebuilt from the three [preservation] laws
 * of [AVL.removal]; it takes the fact that [cmp] decides a strict order as
 * [insert] does.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> A -> SortedSet cmp -> SortedSet cmp]
 *)
Definition remove
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : SortedSet cmp) .
  match s with
  | SortedSet.introduction t p =>
      SortedSet.introduction
        (AVL.remove cmp a t)
        (Biconditional.backward.elimination
          (AVL.validity.reflection C (AVL.remove cmp a t))
          (match Biconditional.forward.elimination (AVL.validity.reflection C t) p with
            | Conjunction.introduction m (Conjunction.introduction b o) =>
              conjoin (AVL.removal.preservation.measurement cmp a t m),
                (conjoin (AVL.removal.preservation.balance cmp a t m b),
                  (AVL.removal.preservation.order C a t o))
            end))
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The tree inside. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, SortedSet cmp -> AVL A] *)
Definition avl := fun {A : Type} {cmp : A -> A -> Comparison} (s : SortedSet cmp) .
  match s with
  | SortedSet.introduction t _ => t
  end.

(* The elements in order. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, SortedSet cmp -> List A] *)
Definition list := fun {A : Type} {cmp : A -> A -> Comparison} (s : SortedSet cmp) .
  BinaryTree.convert.into.list (AVL.convert.into.tree (convert.into.avl s)).

End into. (* convert.into *)

Module from. (* convert.from *)

(* The elements of [l] inserted from the left; an element that occurs twice
 * is held once.
 *)
(* [forall {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop},
 *   Comparable cmp lt -> List A -> SortedSet cmp]
 *)
Definition list
  := fun {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (l : List A) .
  List.fold_left (fun (s : SortedSet cmp) (a : A) . insert a s) (empty cmp) l.

End from. (* convert.from *)

End convert. (* convert *)

(* The search of [AVL.contains] on the tree inside; it needs no proof. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, A -> SortedSet cmp -> Bool] *)
Definition contains := fun {A : Type} {cmp : A -> A -> Comparison} (a : A) (s : SortedSet cmp) .
  AVL.contains cmp a (convert.into.avl s).

(* The number of elements. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, SortedSet cmp -> Nat0] *)
Definition size := fun {A : Type} {cmp : A -> A -> Comparison} (s : SortedSet cmp) .
  BinaryTree.size (AVL.convert.into.tree (convert.into.avl s)).

(* [f] applied to the elements in order, the accumulator first, as
 * [List.fold_left] takes it.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {B : Type},
 *   (B -> A -> B) -> B -> SortedSet cmp -> B]
 *)
Definition fold := fun {A : Type} {cmp : A -> A -> Comparison} {B : Type} (f : B -> A -> B)
                    (z : B) (s : SortedSet cmp) .
  List.fold_left f z (convert.into.list s).

(* The same tree inside: two sets of the same elements in trees of two
 * shapes are two values.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison},
 *    (A -> A -> Bool) -> SortedSet cmp -> SortedSet cmp -> Bool]
 *)
Definition test := fun {A : Type} {cmp : A -> A -> Comparison} (tester : A -> A -> Bool)
                    (s1 : SortedSet cmp) (s2 : SortedSet cmp) .
  AVL.test tester (convert.into.avl s1) (convert.into.avl s2).

(* [forall {A : Type} {cmp : A -> A -> Comparison}, SortedSet cmp -> SortedSet cmp -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [forall {A : Type} {cmp : A -> A -> Comparison}, SortedSet cmp -> SortedSet cmp -> Bool] *)
Abbreviation discern := Discernible.discern.

(* emptiness *)
Theorem emptiness
  : forall {A : Type} (cmp : A -> A -> Comparison) (a : A), contains a (empty cmp) = false.
Proof.
  intros A cmp a.
  simpl contains, convert.into.avl, empty in |- *.
  simpl in |- *.
  quod idem est.
Qed.

Module insertion. (* insertion *)

(* The search on the tree after [AVL.insert] answers the tree's membership,
 * since the tree is still ordered; the membership law of [AVL.insert] then
 * carries it back to a search on the tree before.
 *)
(* insertion.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (b : A) (s : SortedSet cmp),
      contains b (insert a s) = true <-> b = a \/ contains b s = true.
Proof.
  intros A cmp lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.forward.elimination (AVL.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof o' := AVL.insertion.preservation.order &C &a &t &o.
  let proof after := AVL.search.specification &C &b (AVL.insert &cmp &a &t) &o'.
  let proof added := AVL.insertion.membership &C &a &b &t.
  let proof before := AVL.search.specification &C &b &t &o.
  lemma shown
    : AVL.contains &cmp &b (AVL.insert &cmp &a &t) = true
      <-> &b = &a \/ AVL.contains &cmp &b &t = true.
  {
    divide et impera.
    - intro h.
      modus aequans &after, &h |- h1.
      modus aequans &added, &h1 |- h2.
      match &h2 with | e | inside end.
      + ipso (disjoin &e, _).
      + ipso (disjoin _, (modus aequans &before, &inside)).
    - intro h.
      match &h with | e | found end.
      + modus aequans &added, (disjoin &e, _) |- h1.
        ipso (modus aequans &after, &h1).
      + modus aequans &before, &found |- inside.
        modus aequans &added, (disjoin _, &inside) |- h1.
        ipso (modus aequans &after, &h1).
  }
  ipso &shown.
Qed.

Module size. (* insertion.size *)

(* insertion.size.growth *)
Theorem growth
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : SortedSet cmp),
      contains a s = false -> size (insert a s) = (++ (size s))%n0.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, insert, convert.into.avl in |- *.
  ipso (AVL.insertion.size.growth &cmp &a &t).
Qed.

(* insertion.size.invariance *)
Theorem invariance
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : SortedSet cmp),
      contains a s = true -> size (insert a s) = size s.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, insert, convert.into.avl in |- *.
  ipso (AVL.insertion.size.invariance &cmp &a &t).
Qed.

End size. (* insertion.size *)

End insertion. (* insertion *)

Module removal. (* removal *)

(* The search on the tree after [AVL.remove] answers the tree's membership,
 * since the tree is still ordered; the membership law of [AVL.remove] then
 * carries it back to a search on the tree before.
 *)
(* removal.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (b : A) (s : SortedSet cmp),
      contains b (remove a s) = true <-> contains b s = true /\ ~ (b = a).
Proof.
  intros A cmp lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.forward.elimination (AVL.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof o' := AVL.removal.preservation.order &C &a &t &o.
  let proof after := AVL.search.specification &C &b (AVL.remove &cmp &a &t) &o'.
  let proof removed := AVL.removal.membership &C &a &b &t &o.
  let proof before := AVL.search.specification &C &b &t &o.
  lemma shown
    : AVL.contains &cmp &b (AVL.remove &cmp &a &t) = true
      <-> AVL.contains &cmp &b &t = true /\ ~ (&b = &a).
  {
    divide et impera.
    - intro h.
      modus aequans &after, &h |- h1.
      modus aequans &removed, &h1 |- h2.
      match &h2 with | inside differs end.
      ipso (conjoin (modus aequans &before, &inside), &differs).
    - intro h.
      match &h with | found differs end.
      modus aequans &before, &found |- inside.
      modus aequans &removed, (conjoin &inside, &differs) |- h1.
      ipso (modus aequans &after, &h1).
  }
  ipso &shown.
Qed.

Module size. (* removal.size *)

(* removal.size.shrinkage *)
Theorem shrinkage
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : SortedSet cmp),
      contains a s = true -> (++ (size (remove a s)))%n0 = size s.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, remove, convert.into.avl in |- *.
  ipso (AVL.removal.size.shrinkage &cmp &a &t).
Qed.

(* removal.size.invariance *)
Theorem invariance
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : SortedSet cmp),
      contains a s = false -> size (remove a s) = size s.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, remove, convert.into.avl in |- *.
  ipso (AVL.removal.size.invariance &cmp &a &t).
Qed.

End size. (* removal.size *)

End removal. (* removal *)

Module conversion. (* conversion *)

(* conversion.injectivity *)
Theorem injectivity
  : forall {A : Type} {cmp : A -> A -> Comparison} (s1 : SortedSet cmp) (s2 : SortedSet cmp),
      convert.into.avl s1 = convert.into.avl s2 -> s1 = s2.
Proof.
  intros A cmp s1 s2.
  match &s1 with | introduction t1 p1 end.
  match &s2 with | introduction t2 p2 end.
  simpl convert.into.avl in |- *.
  intro e.
  extro &p2.
  match &e with end.
  intro p2.
  ipso (congru (SortedSet.introduction &t1), (Assert.uniqueness _ &p1 &p2)).
Qed.

(* conversion.size *)
Theorem size
  : forall {A : Type} {cmp : A -> A -> Comparison} (s : SortedSet cmp),
      (|| convert.into.list s ||)%list = size s.
Proof.
  intros A cmp s.
  match &s with | introduction t p end.
  ipso (BinaryTree.conversion.size (AVL.convert.into.tree &t)).
Qed.

Module list. (* conversion.list *)

(* conversion.list.emptiness *)
Theorem emptiness
  : forall {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Comparable cmp lt},
      @convert.from.list A cmp lt C []%list = empty cmp.
Proof.
  intros A cmp lt C.
  simpl convert.from.list in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* The last element of the list is inserted last. *)
(* conversion.list.appending *)
Theorem appending
  : forall {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (l : List A) (a : A),
      convert.from.list cmp (List.append l a) = insert a (convert.from.list cmp l).
Proof.
  intros A cmp lt C l a.
  simpl convert.from.list in |- *.
  leibniz
    (List.appending.specification &l &a),
    (List.folding.left.composition.over.concatenation
      (fun (s : SortedSet &cmp) (b : &A) . insert b s) (empty &cmp) &l (&a :: [])%list)
    in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* The fold runs over a set [s0] that stands for the elements already
 * inserted: an element is in the end exactly when it was in [s0] or is in
 * the rest of the list.
 *)
(* conversion.list.membership *)
Theorem membership
  : forall {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (l : List A),
      contains a (convert.from.list cmp l) = true <-> (l contains_member a)%list.
Proof.
  intros A cmp lt C a l.
  let ins := fun (s : SortedSet &cmp) (b : &A) . insert b s.
  lemma general
    : forall (k : List &A) (s0 : SortedSet &cmp),
        contains &a (List.fold_left &ins s0 k) = true
        <-> contains &a s0 = true \/ (k contains_member &a)%list.
  {
    intro k.
    match &k with | | b k' by IH end per List.induction.
    - intro s0.
      simpl in |- *.
      divide et impera.
      + intro c.
        ipso (disjoin &c, _).
      + intro d.
        match &d with | c | f end.
        * ipso &c.
        * ex &f quodlibet.
    - intro s0.
      lemma step
        : List.fold_left &ins &s0 (&b :: &k')%list = List.fold_left &ins (&ins &s0 &b) &k'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &step in |- *.
      let proof i := &IH (&ins &s0 &b).
      let proof m := insertion.membership &b &a &s0.
      divide et impera.
      + intro c.
        modus aequans &i, &c |- d.
        match &d with | c1 | c2 end.
        * modus aequans &m, &c1 |- e.
          match &e with | e1 | e2 end.
          -- ipso (disjoin _, (disjoin &e1, _)).
          -- ipso (disjoin &e2, _).
        * ipso (disjoin _, (disjoin _, &c2)).
      + intro d.
        match &d with | c0 | d' end.
        * modus aequans &m, (disjoin _, &c0) |- c1.
          ipso (modus aequans &i, (disjoin &c1, _)).
        * match &d' with | e | ck end.
          -- modus aequans &m, (disjoin &e, _) |- c1.
            ipso (modus aequans &i, (disjoin &c1, _)).
          -- ipso (modus aequans &i, (disjoin _, &ck)).
  }
  simpl convert.from.list in |- *.
  let &ins in |- *.
  let proof g := &general &l (empty &cmp).
  let proof ce := SortedSet.emptiness &cmp &a.
  divide et impera.
  - intro c.
    modus aequans &g, &c |- d.
    match &d with | c0 | cl end.
    + leibniz &ce in &c0.
      ex &c0 quodlibet.
    + ipso &cl.
  - intro cl.
    ipso (modus aequans &g, (disjoin _, &cl)).
Qed.

End list. (* conversion.list *)

End conversion. (* conversion *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall {A : Type} {cmp : A -> A -> Comparison} (tester : A -> A -> Bool),
      Discernible tester ->
      forall (s1 : SortedSet cmp) (s2 : SortedSet cmp), test tester s1 s2 = true <-> s1 = s2.
Proof.
  intros A cmp tester D s1 s2.
  simpl test in |- *.
  let proof r := AVL.test.reflection &tester &D (convert.into.avl &s1) (convert.into.avl &s2).
  divide et impera.
  - intro e.
    ipso (conversion.injectivity &s1 &s2 (modus aequans &r, &e)).
  - intro e.
    ipso (modus aequans &r, (congru convert.into.avl, &e)).
Qed.

End test. (* test *)

(* A set tells its values apart when its elements do. *)
Instance discernible
  : forall {A : Type} {cmp : A -> A -> Comparison} {tester : A -> A -> Bool},
      Discernible tester -> Discernible (@test A cmp tester) :=
  fun (A : Type) (cmp : A -> A -> Comparison) (tester : A -> A -> Bool)
    (D : Discernible tester) .
    ({| Discernible.reflection := test.reflection tester D |}).

End SortedSet. (* SortedSet *)

Abbreviation SortedSet := SortedSet.T.

Existing Instance SortedSet.discernible.
