(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Base.Comparison.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Collection.Tree.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Comparable.
From JW Require Import Types.Typeclass.Discernible.

Local Unset Elimination Schemes.

(* [Menge] is the word Georg Cantor used for a set; [Set] is a keyword of
 * Rocq and names no module.
 *)
Module Menge. (* Menge *)

(* A set of elements kept in the order [cmp] decides: an AVL tree together
 * with the proof that it passes [Tree.Avl.is_valid], so that every value of the
 * type is measured, balanced and ordered, and no law needs those premises.
 *)
Module Sorted. (* Menge.Sorted *)

(* The proof is a [Bool] check under [Assert], whose proofs are all equal,
 * so two sets with the same tree are the same set.
 *)
Inductive T {A : Type} (cmp : A -> A -> Comparison) : Type :=
  | introduction : forall (t : Tree.Avl A), Assert (Tree.Avl.is_valid cmp t) -> T cmp.

(* [A] and [cmp] are read off the tree and the proof. *)
Arguments introduction {A} {cmp} t p.

Abbreviation Sorted := T.

(* The set with no element. The check computes to [true] on a leaf, so
 * [Verum]'s proof [I] is its proof.
 *)
(* [forall {A : Type}, (A -> A -> Comparison) -> Sorted cmp] *)
Definition empty := fun {A : Type} (cmp : A -> A -> Comparison) .
  @Menge.Sorted.introduction A cmp Tree.Avl.Leaf I.

(* [Tree.Avl.insert], with the proof rebuilt from the three [preservation] laws
 * of [Tree.Avl.insertion]. Keeping the order needs [cmp] to decide a strict
 * order, so [insert] takes that fact as an instance.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> A -> Sorted cmp -> Sorted cmp]
 *)
Definition insert
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : Sorted cmp) .
  match s with
  | Menge.Sorted.introduction t p =>
      Menge.Sorted.introduction
        (Tree.Avl.insert cmp a t)
        (Biconditional.backward.elimination
          (Tree.Avl.validity.reflection C (Tree.Avl.insert cmp a t))
          (match Biconditional.forward.elimination (Tree.Avl.validity.reflection C t) p with
            | Conjunction.introduction m (Conjunction.introduction b o) =>
              conjoin (Tree.Avl.insertion.preservation.measurement cmp a t m),
                (conjoin (Tree.Avl.insertion.preservation.balance cmp a t m b),
                  (Tree.Avl.insertion.preservation.order C a t o))
            end))
  end.

(* [Tree.Avl.remove], with the proof rebuilt from the three [preservation] laws
 * of [Tree.Avl.removal]; it takes the fact that [cmp] decides a strict order as
 * [insert] does.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> A -> Sorted cmp -> Sorted cmp]
 *)
Definition remove
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : Sorted cmp) .
  match s with
  | Menge.Sorted.introduction t p =>
      Menge.Sorted.introduction
        (Tree.Avl.remove cmp a t)
        (Biconditional.backward.elimination
          (Tree.Avl.validity.reflection C (Tree.Avl.remove cmp a t))
          (match Biconditional.forward.elimination (Tree.Avl.validity.reflection C t) p with
            | Conjunction.introduction m (Conjunction.introduction b o) =>
              conjoin (Tree.Avl.removal.preservation.measurement cmp a t m),
                (conjoin (Tree.Avl.removal.preservation.balance cmp a t m b),
                  (Tree.Avl.removal.preservation.order C a t o))
            end))
  end.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The tree inside. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, Sorted cmp -> Tree.Avl A] *)
Definition avl := fun {A : Type} {cmp : A -> A -> Comparison} (s : Sorted cmp) .
  match s with
  | Menge.Sorted.introduction t _ => t
  end.

(* The elements in order. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, Sorted cmp -> List A] *)
Definition list := fun {A : Type} {cmp : A -> A -> Comparison} (s : Sorted cmp) .
  Tree.Binary.convert.into.list (Tree.Avl.convert.into.tree (convert.into.avl s)).

End into. (* convert.into *)

Module from. (* convert.from *)

(* The elements of [l] inserted from the left; an element that occurs twice
 * is held once.
 *)
(* [forall {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop},
 *   Comparable cmp lt -> List A -> Sorted cmp]
 *)
Definition list
  := fun {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (l : List A) .
  List.fold_left (fun (s : Sorted cmp) (a : A) . insert a s) (empty cmp) l.

End from. (* convert.from *)

End convert. (* convert *)

(* The search of [Tree.Avl.contains] on the tree inside; it needs no proof. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, A -> Sorted cmp -> Bool] *)
Definition contains := fun {A : Type} {cmp : A -> A -> Comparison} (a : A) (s : Sorted cmp) .
  Tree.Avl.contains cmp a (convert.into.avl s).

(* The number of elements. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, Sorted cmp -> Nat0] *)
Definition size := fun {A : Type} {cmp : A -> A -> Comparison} (s : Sorted cmp) .
  Tree.Binary.size (Tree.Avl.convert.into.tree (convert.into.avl s)).

(* [f] applied to the elements in order, the accumulator first, as
 * [List.fold_left] takes it.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {B : Type},
 *   (B -> A -> B) -> B -> Sorted cmp -> B]
 *)
Definition fold := fun {A : Type} {cmp : A -> A -> Comparison} {B : Type} (f : B -> A -> B)
                    (z : B) (s : Sorted cmp) .
  List.fold_left f z (convert.into.list s).

(* The elements that pass [p], gathered into a set of their own. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> (A -> Bool) -> Sorted cmp -> Sorted cmp]
 *)
Definition filter
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (p : A -> Bool) (s : Sorted cmp) .
  convert.from.list cmp (List.filter p (convert.into.list s)).

(* The elements of [t] inserted into [s] one by one. *)
(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> Sorted cmp -> Sorted cmp -> Sorted cmp]
 *)
Definition union
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (s : Sorted cmp) (t : Sorted cmp) .
  fold (fun (u : Sorted cmp) (a : A) . insert a u) s t.

(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> Sorted cmp -> Sorted cmp -> Sorted cmp]
 *)
Definition intersection
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (s : Sorted cmp) (t : Sorted cmp) .
  filter (fun (a : A) . contains a t) s.

(* [forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop},
 *   Comparable cmp lt -> Sorted cmp -> Sorted cmp -> Sorted cmp]
 *)
Definition difference
  := fun {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (s : Sorted cmp) (t : Sorted cmp) .
  filter (fun (a : A) . Bool.negate (contains a t)) s.

(* Whether every element of [s] is in [t], asked of the elements in order;
 * [includes s t] reads as [contains a s] does, the container last.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison}, Sorted cmp -> Sorted cmp -> Bool] *)
Definition includes := fun {A : Type} {cmp : A -> A -> Comparison} (s : Sorted cmp)
                        (t : Sorted cmp) .
  fold (fun (b : Bool) (a : A) . Bool.and b (contains a t)) true s.

(* The same tree inside: two sets of the same elements in trees of two
 * shapes are two values.
 *)
(* [forall {A : Type} {cmp : A -> A -> Comparison},
 *    (A -> A -> Bool) -> Sorted cmp -> Sorted cmp -> Bool]
 *)
Definition test := fun {A : Type} {cmp : A -> A -> Comparison} (tester : A -> A -> Bool)
                    (s1 : Sorted cmp) (s2 : Sorted cmp) .
  Tree.Avl.test tester (convert.into.avl s1) (convert.into.avl s2).

(* [forall {A : Type} {cmp : A -> A -> Comparison}, Sorted cmp -> Sorted cmp -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [forall {A : Type} {cmp : A -> A -> Comparison}, Sorted cmp -> Sorted cmp -> Bool] *)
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

(* The search on the tree after [Tree.Avl.insert] answers the tree's membership,
 * since the tree is still ordered; the membership law of [Tree.Avl.insert] then
 * carries it back to a search on the tree before.
 *)
(* insertion.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (b : A) (s : Sorted cmp),
      contains b (insert a s) = true <-> b = a \/ contains b s = true.
Proof.
  intros A cmp lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.forward.elimination (Tree.Avl.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof o' := Tree.Avl.insertion.preservation.order &C &a &t &o.
  let proof after := Tree.Avl.search.specification &C &b (Tree.Avl.insert &cmp &a &t) &o'.
  let proof added := Tree.Avl.insertion.membership &C &a &b &t.
  let proof before := Tree.Avl.search.specification &C &b &t &o.
  lemma shown
    : Tree.Avl.contains &cmp &b (Tree.Avl.insert &cmp &a &t) = true
      <-> &b = &a \/ Tree.Avl.contains &cmp &b &t = true.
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

Module iteration. (* insertion.iteration *)

(* The elements of [k] inserted into [s0] from the left: an element is in
 * the end exactly when it was in [s0] or is in [k].
 *)
(* insertion.iteration.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s0 : Sorted cmp) (k : List A),
      contains a (List.fold_left (fun (u : Sorted cmp) (b : A) . insert b u) s0 k) = true
      <-> contains a s0 = true \/ (k contains_member a)%list.
Proof.
  intros A cmp lt C a s0 k.
  let ins := fun (u : Sorted &cmp) (b : &A) . insert b u.
  let &ins in |- *.
  extro &s0.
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
Qed.

End iteration. (* insertion.iteration *)

Module size. (* insertion.size *)

(* insertion.size.growth *)
Theorem growth
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : Sorted cmp),
      contains a s = false -> size (insert a s) = (++ (size s))%n0.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, insert, convert.into.avl in |- *.
  ipso (Tree.Avl.insertion.size.growth &cmp &a &t).
Qed.

(* insertion.size.invariance *)
Theorem invariance
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : Sorted cmp),
      contains a s = true -> size (insert a s) = size s.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, insert, convert.into.avl in |- *.
  ipso (Tree.Avl.insertion.size.invariance &cmp &a &t).
Qed.

End size. (* insertion.size *)

End insertion. (* insertion *)

Module removal. (* removal *)

(* The search on the tree after [Tree.Avl.remove] answers the tree's membership,
 * since the tree is still ordered; the membership law of [Tree.Avl.remove] then
 * carries it back to a search on the tree before.
 *)
(* removal.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (b : A) (s : Sorted cmp),
      contains b (remove a s) = true <-> contains b s = true /\ ~ (b = a).
Proof.
  intros A cmp lt C a b s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.forward.elimination (Tree.Avl.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof o' := Tree.Avl.removal.preservation.order &C &a &t &o.
  let proof after := Tree.Avl.search.specification &C &b (Tree.Avl.remove &cmp &a &t) &o'.
  let proof removed := Tree.Avl.removal.membership &C &a &b &t &o.
  let proof before := Tree.Avl.search.specification &C &b &t &o.
  lemma shown
    : Tree.Avl.contains &cmp &b (Tree.Avl.remove &cmp &a &t) = true
      <-> Tree.Avl.contains &cmp &b &t = true /\ ~ (&b = &a).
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
      {C : Comparable cmp lt} (a : A) (s : Sorted cmp),
      contains a s = true -> (++ (size (remove a s)))%n0 = size s.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, remove, convert.into.avl in |- *.
  ipso (Tree.Avl.removal.size.shrinkage &cmp &a &t).
Qed.

(* removal.size.invariance *)
Theorem invariance
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : Sorted cmp),
      contains a s = false -> size (remove a s) = size s.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  simpl contains, size, remove, convert.into.avl in |- *.
  ipso (Tree.Avl.removal.size.invariance &cmp &a &t).
Qed.

End size. (* removal.size *)

End removal. (* removal *)

Module conversion. (* conversion *)

(* conversion.injectivity *)
Theorem injectivity
  : forall {A : Type} {cmp : A -> A -> Comparison} (s1 : Sorted cmp) (s2 : Sorted cmp),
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
  ipso (congru (Menge.Sorted.introduction &t1), (Assert.uniqueness _ &p1 &p2)).
Qed.

(* conversion.size *)
Theorem size
  : forall {A : Type} {cmp : A -> A -> Comparison} (s : Sorted cmp),
      (|| convert.into.list s ||)%list = size s.
Proof.
  intros A cmp s.
  match &s with | introduction t p end.
  ipso (Tree.Binary.conversion.size (Tree.Avl.convert.into.tree &t)).
Qed.

(* The search answers the membership of the tree, since the tree is ordered,
 * and the tree's members are those of its list.
 *)
(* conversion.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (s : Sorted cmp),
      contains a s = true <-> (convert.into.list s contains_member a)%list.
Proof.
  intros A cmp lt C a s.
  match &s with | introduction t p end.
  let proof parts := Biconditional.forward.elimination (Tree.Avl.validity.reflection &C &t) &p.
  match &parts with | m rest end.
  match &rest with | bt o end.
  let proof found := Tree.Avl.search.specification &C &a &t &o.
  let proof listed := Tree.Binary.conversion.membership &a (Tree.Avl.convert.into.tree &t).
  ipso (Biconditional.transitivity &found &listed).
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
      (fun (s : Sorted &cmp) (b : &A) . insert b s) (empty &cmp) &l (&a :: [])%list)
    in |- *.
  simpl in |- *.
  quod idem est.
Qed.

(* [insertion.iteration.membership] from the empty set, which holds nothing. *)
(* conversion.list.membership *)
Theorem membership
  : forall {A : Type} (cmp : A -> A -> Comparison) {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (a : A) (l : List A),
      contains a (convert.from.list cmp l) = true <-> (l contains_member a)%list.
Proof.
  intros A cmp lt C a l.
  let proof g := insertion.iteration.membership &a (empty &cmp) &l.
  let proof ce := Menge.Sorted.emptiness &cmp &a.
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

Module filtering. (* filtering *)

(* filtering.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (p : A -> Bool) (b : A) (s : Sorted cmp),
      contains b (filter p s) = true <-> contains b s = true /\ p b = true.
Proof.
  intros A cmp lt C p b s.
  let proof built := conversion.list.membership &cmp &b (List.filter &p (convert.into.list &s)).
  let proof kept := List.filtering.specification &p &b (convert.into.list &s).
  let proof held := conversion.membership &b &s.
  divide et impera.
  - intro c.
    modus aequans &built, &c |- m.
    modus aequans &kept, &m |- both.
    match &both with | ms pb end.
    ipso (conjoin (modus aequans &held, &ms), &pb).
  - intro h.
    match &h with | cs pb end.
    modus aequans &held, &cs |- ms.
    modus aequans &kept, (conjoin &ms, &pb) |- m.
    ipso (modus aequans &built, &m).
Qed.

Module size. (* filtering.size *)

(* Each insert adds at most one element, so the set built from the filtered
 * list has no more elements than that list, and the filtered list no more
 * than the list of [s].
 *)
(* filtering.size.bound *)
Theorem bound
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (p : A -> Bool) (s : Sorted cmp),
      (size (filter p s) <= size s)%n0.
Proof.
  intros A cmp lt C p s.
  lemma built
    : forall (k : List &A) (s0 : Sorted &cmp),
        (size (List.fold_left (fun (u : Sorted &cmp) (c : &A) . insert c u) s0 k)
          <= (|| k ||)%list + size s0)%n0.
  {
    intro k.
    match &k with | | b k' by IH end per List.induction.
    - intro s0.
      simpl in |- *.
      ipso (Comparable.order.reflexivity (size &s0)).
    - intro s0.
      lemma step
        : List.fold_left (fun (u : Sorted &cmp) (c : &A) . insert c u) &s0 (&b :: &k')%list
          = List.fold_left (fun (u : Sorted &cmp) (c : &A) . insert c u) (insert &b &s0) &k'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &step in |- *.
      lemma grow : (size (insert &b &s0) <= ++ (size &s0))%n0.
      {
        match (contains &b &s0) with | | end |- c.
        - leibniz (insertion.size.invariance &b &s0 &c) in |- *.
          ipso
            (Comparable.order.strict.weakening _ _
              (Nat0.increment.order.extensivity (size &s0))).
        - leibniz (insertion.size.growth &b &s0 &c) in |- *.
          ipso (Comparable.order.reflexivity _).
      }
      let proof i := &IH (insert &b &s0).
      let proof shift := Nat0.addition.order.monotonicity (|| &k' ||)%list _ _ &grow.
      lemma same
        : ((|| &k' ||)%list + ++ (size &s0) = ++ ((|| &k' ||)%list) + size &s0)%n0.
      {
        leibniz
          (Nat0.increment.specification (size &s0)),
          (Nat0.increment.specification (|| &k' ||)%list),
          <- (Nat0.addition.associativity (|| &k' ||)%list 1%n0 (size &s0)),
          (Nat0.addition.commutativity (|| &k' ||)%list 1%n0)
          in |- *.
        quod idem est.
      }
      let proof chain := Comparable.order.transitivity _ _ _ &i &shift.
      leibniz &same in &chain.
      ipso &chain.
  }
  lemma kept
    : forall (l : List &A), ((|| List.filter &p l ||)%list <= (|| l ||)%list)%n0.
  {
    intro l.
    match &l with | | a l' by IH end per List.induction.
    - simpl in |- *.
      ipso (Comparable.order.reflexivity _).
    - simpl in |- *.
      match (&p &a) with | | end |- c.
      + simpl in |- *.
        leibniz
          (Nat0.increment.specification (|| List.filter &p &l' ||)%list),
          (Nat0.increment.specification (|| &l' ||)%list)
          in |- *.
        ipso (Nat0.addition.order.monotonicity 1%n0 _ _ &IH).
      + ipso
          (Comparable.order.transitivity _ _ _ &IH
            (Comparable.order.strict.weakening _ _
              (Nat0.increment.order.extensivity (|| &l' ||)%list))).
  }
  let proof l1 := &built (List.filter &p (convert.into.list &s)) (empty &cmp).
  lemma z : size (empty &cmp) = 0%n0.
  {
    simpl size, convert.into.avl, empty in |- *.
    simpl in |- *.
    quod idem est.
  }
  leibniz &z in &l1.
  match (Nat0.addition.identity (|| List.filter &p (convert.into.list &s) ||)%list) with | _ r end.
  leibniz &r in &l1.
  let proof l2 := &kept (convert.into.list &s).
  leibniz (conversion.size &s) in &l2.
  ipso (Comparable.order.transitivity _ _ _ &l1 &l2).
Qed.

End size. (* filtering.size *)

End filtering. (* filtering *)

Module union. (* union *)

(* union.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (b : A) (s : Sorted cmp) (t : Sorted cmp),
      contains b (union s t) = true <-> contains b s = true \/ contains b t = true.
Proof.
  intros A cmp lt C b s t.
  let proof g := insertion.iteration.membership &b &s (convert.into.list &t).
  let proof held := conversion.membership &b &t.
  divide et impera.
  - intro c.
    modus aequans &g, &c |- d.
    match &d with | cs | m end.
    + ipso (disjoin &cs, _).
    + ipso (disjoin _, (modus aequans &held, &m)).
  - intro d.
    match &d with | cs | ct end.
    + ipso (modus aequans &g, (disjoin &cs, _)).
    + ipso (modus aequans &g, (disjoin _, (modus aequans &held, &ct))).
Qed.

Module size. (* union.size *)

(* No insert loses an element, so the union holds at least what [s] holds. *)
(* union.size.extensivity *)
Theorem extensivity
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (s : Sorted cmp) (t : Sorted cmp),
      (size s <= size (union s t))%n0.
Proof.
  intros A cmp lt C s t.
  lemma general
    : forall (k : List &A) (s0 : Sorted &cmp),
        (size s0 <= size (List.fold_left (fun (u : Sorted &cmp) (c : &A) . insert c u) s0 k))%n0.
  {
    intro k.
    match &k with | | b k' by IH end per List.induction.
    - intro s0.
      simpl in |- *.
      ipso (Comparable.order.reflexivity (size &s0)).
    - intro s0.
      lemma step
        : List.fold_left (fun (u : Sorted &cmp) (c : &A) . insert c u) &s0 (&b :: &k')%list
          = List.fold_left (fun (u : Sorted &cmp) (c : &A) . insert c u) (insert &b &s0) &k'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &step in |- *.
      lemma grow : (size &s0 <= size (insert &b &s0))%n0.
      {
        match (contains &b &s0) with | | end |- c.
        - leibniz (insertion.size.invariance &b &s0 &c) in |- *.
          ipso (Comparable.order.reflexivity _).
        - leibniz (insertion.size.growth &b &s0 &c) in |- *.
          ipso
            (Comparable.order.strict.weakening _ _
              (Nat0.increment.order.extensivity (size &s0))).
      }
      ipso (Comparable.order.transitivity _ _ _ &grow (&IH (insert &b &s0))).
  }
  ipso (&general (convert.into.list &t) &s).
Qed.

End size. (* union.size *)

End union. (* union *)

Module intersection. (* intersection *)

(* intersection.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (b : A) (s : Sorted cmp) (t : Sorted cmp),
      contains b (intersection s t) = true <-> contains b s = true /\ contains b t = true.
Proof.
  intros A cmp lt C b s t.
  ipso (filtering.membership (fun (a : &A) . contains a &t) &b &s).
Qed.

Module size. (* intersection.size *)

(* intersection.size.bound *)
Theorem bound
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (s : Sorted cmp) (t : Sorted cmp),
      (size (intersection s t) <= size s)%n0.
Proof.
  intros A cmp lt C s t.
  ipso (filtering.size.bound (fun (a : &A) . contains a &t) &s).
Qed.

End size. (* intersection.size *)

End intersection. (* intersection *)

Module difference. (* difference *)

(* difference.membership *)
Theorem membership
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (b : A) (s : Sorted cmp) (t : Sorted cmp),
      contains b (difference s t) = true <-> contains b s = true /\ contains b t = false.
Proof.
  intros A cmp lt C b s t.
  let proof f := filtering.membership (fun (a : &A) . Bool.negate (contains a &t)) &b &s.
  match (contains &b &t) with | | end |- c.
  - divide et impera.
    + intro h.
      modus aequans &f, &h |- both.
      match &both with | cs n end.
      leibniz &c in &n.
      simpl in &n.
      ex &n quodlibet.
    + intro h.
      match &h with | cs f' end.
      ex &f' quodlibet.
  - divide et impera.
    + intro h.
      modus aequans &f, &h |- both.
      match &both with | cs n end.
      ipso (conjoin &cs, (refl Bool.false)).
    + intro h.
      match &h with | cs e end.
      lemma n : Bool.negate (contains &b &t) = true.
      {
        leibniz &c in |- *.
        simpl in |- *.
        quod idem est.
      }
      ipso (modus aequans &f, (conjoin &cs, &n)).
Qed.

End difference. (* difference *)

Module inclusion. (* inclusion *)

(* The test runs over a [Bool] [b0] that stands for the elements already
 * asked: it answers [true] in the end exactly when [b0] was [true] and every
 * element of the rest of the list is in [t].
 *)
(* inclusion.reflection *)
Theorem reflection
  : forall {A : Type} {cmp : A -> A -> Comparison} {lt : A -> A -> Prop}
      {C : Comparable cmp lt} (s : Sorted cmp) (t : Sorted cmp),
      includes s t = true <-> (forall (x : A), contains x s = true -> contains x t = true).
Proof.
  intros A cmp lt C s t.
  let all := fun (b : Bool) (a : &A) . Bool.and b (contains a &t).
  lemma general
    : forall (k : List &A) (b0 : Bool),
        List.fold_left &all b0 k = true
        <-> b0 = true /\ (forall (x : &A), (k contains_member x)%list -> contains x &t = true).
  {
    intro k.
    match &k with | | a k' by IH end per List.induction.
    - intro b0.
      simpl in |- *.
      divide et impera.
      + intro e.
        lemma none : forall (x : &A), Falsum -> contains x &t = true.
        {
          intros x f.
          ex &f quodlibet.
        }
        ipso (conjoin &e, &none).
      + intro h.
        match &h with | e _ end.
        ipso &e.
    - intro b0.
      lemma step
        : List.fold_left &all &b0 (&a :: &k')%list = List.fold_left &all (&all &b0 &a) &k'.
      {
        simpl in |- *.
        quod idem est.
      }
      leibniz &step in |- *.
      let proof i := &IH (&all &b0 &a).
      let proof both := Bool.conjunction.truth.specification &b0 (contains &a &t).
      divide et impera.
      + intro h.
        modus aequans &i, &h |- h'.
        match &h' with | head rest end.
        modus aequans &both, &head |- parts.
        match &parts with | e ta end.
        lemma every
          : forall (x : &A), ((&a :: &k') contains_member x)%list -> contains x &t = true.
        {
          intros x m.
          match &m with | xa | mk end.
          - leibniz &xa in |- *.
            ipso &ta.
          - ipso (&rest &x &mk).
        }
        ipso (conjoin &e, &every).
      + intro h.
        match &h with | e every end.
        let proof ta := &every &a (disjoin (refl &a), _).
        modus aequans &both, (conjoin &e, &ta) |- head.
        lemma rest
          : forall (x : &A), (&k' contains_member x)%list -> contains x &t = true.
        {
          intros x m.
          ipso (&every &x (disjoin _, &m)).
        }
        ipso (modus aequans &i, (conjoin &head, &rest)).
  }
  simpl includes, fold in |- *.
  let &all in |- *.
  let proof g := &general (convert.into.list &s) Bool.true.
  divide et impera.
  - intro h.
    modus aequans &g, &h |- h'.
    match &h' with | _ every end.
    intros x c.
    ipso (&every &x (modus aequans (conversion.membership &x &s), &c)).
  - intro h.
    lemma every
      : forall (x : &A), (convert.into.list &s contains_member x)%list -> contains x &t = true.
    {
      intros x m.
      ipso (&h &x (modus aequans (conversion.membership &x &s), &m)).
    }
    ipso (modus aequans &g, (conjoin (refl Bool.true), &every)).
Qed.

End inclusion. (* inclusion *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall {A : Type} {cmp : A -> A -> Comparison} (tester : A -> A -> Bool),
      Discernible tester ->
      forall (s1 : Sorted cmp) (s2 : Sorted cmp), test tester s1 s2 = true <-> s1 = s2.
Proof.
  intros A cmp tester D s1 s2.
  simpl test in |- *.
  let proof r := Tree.Avl.test.reflection &tester &D (convert.into.avl &s1) (convert.into.avl &s2).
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

End Sorted. (* Menge.Sorted *)

Abbreviation Sorted := Sorted.T.

End Menge. (* Menge *)

Existing Instance Menge.Sorted.discernible.
