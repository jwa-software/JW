(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Semigroup.
From JW Require Import Core.All.
From JW Require Import Dialect.ExFalso.
From JW Require Import Dialect.Simpl.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Discernible.
From JW Require Import Types.Typeclass.Functor.
From JW Require Import Types.Typeclass.Membership.
From JW Require Import Types.Typeclass.Sized.

Local Unset Elimination Schemes.

Module NonEmptyList. (* NonEmptyList *)

(* A non-empty list is one element, or one element in front of a non-empty
 * list. It differs from [List] in one ctor: where a list ends with [Nil],
 * this ends with an element, so every value has a first element and the
 * operations that read one are total.
 *)
Inductive T (A : Type) : Type :=
  | One  : A -> T A
  | Cons : A -> T A -> T A.

(* [A] is inferred from the element in both ctors, so neither ever needs
 * writing out.
 *)
Arguments One  {A} a.
Arguments Cons {A} a x.

Abbreviation NonEmptyList := T.

(* The level is reserved in [Core.Notations]; only the meaning belongs
 * here. [List] gives the same token its own meaning in [jw_list_scope],
 * so a reader says which is meant by opening a scope or by writing the
 * delimiter.
 *)
Notation "a :: x" := (Cons a x)
  : jw_non_empty_list_scope.

(* [[a]] is the list of that one element, so a literal ends where [List]'s
 * ends with [[]]: [a :: b :: [c]] against [a :: b :: c :: []]. The
 * brackets are a closed token and take no level, as [[]] does not.
 *)
Notation "[ a ]" := (One a)
  : jw_non_empty_list_scope.

(* Both scopes are open: [jw_list_scope] for [convert.into.list], whose result is a
 * [List], and this type's own for everything else. The one opened later
 * wins where a token is in both, so the [List] readings below carry their
 * delimiter.
 *)
Local Open Scope jw_list_scope.
Local Open Scope jw_non_empty_list_scope.

(* The eliminator that [match ... per] takes, written out. Its content
 * is the [fix]: the proof for [Cons a x] is built from the proof for [x],
 * and following [x] down to [One] is what terminates.
 *)
Definition induction
  : forall (A : Type) (P : NonEmptyList A -> Prop),
      (forall (a : A), P (One a)) ->
      (forall (a : A) (x : NonEmptyList A), P x -> P (Cons a x)) ->
      (forall (x : NonEmptyList A), P x)
  := fun (A : Type) (P : NonEmptyList A -> Prop)
      (base : forall (a : A), P (One a))
      (step : forall (a : A) (x : NonEmptyList A), P x -> P (Cons a x)) .
      fix go (x : NonEmptyList A) : P x :=
        match x with
        | One a     => base a
        | Cons a x' => step a x' (go x')
        end.

(* [forall {A : Type}, NonEmptyList A -> A] *)
Definition head := fun {A : Type} (x : NonEmptyList A) .
  match x with
  | One  a   => a
  | Cons a _ => a
  end.

(* [forall {A : Type}, NonEmptyList A -> A] *)
Fixpoint last {A : Type} (x : NonEmptyList A) : A :=
  match x with
  | One  a    => a
  | Cons _ x' => last x'
  end.

(* The count is a [Nat] rather than a [Nat0]: no value of this type
 * holds nothing, so the zero would name a case that cannot arise.
 *)
(* [forall {A : Type}, NonEmptyList A -> Nat] *)
Fixpoint length {A : Type} (x : NonEmptyList A) : Nat :=
  match x with
  | One  _    => Nat.One
  | Cons _ x' => Nat.Successor (length x')
  end.

Notation "(|| x ||)" := (length x) (only parsing)
  : jw_non_empty_list_scope.

Module convert. (* convert *)

Module into. (* convert.into *)

(* The forgetful map into [List]: every operation of [List] is reachable
 * through it, and a law proved there transports along it.
 *)
(* [forall {A : Type}, NonEmptyList A -> List A] *)
Fixpoint list {A : Type} (x : NonEmptyList A) : List A :=
  match x with
  | One  a    => (a :: [])%list
  | Cons a x' => (a :: list x')%list
  end.

End into. (* convert.into *)

End convert. (* convert *)

(* Joining two non-empty lists needs no empty case: the left one runs out
 * at an element, which is put in front of the right one.
 *)
(* [forall {A : Type}, NonEmptyList A -> NonEmptyList A -> NonEmptyList A] *)
Fixpoint concat {A : Type} (x : NonEmptyList A) (y : NonEmptyList A)
  : NonEmptyList A :=
  match x with
  | One  a    => a :: y
  | Cons a x' => a :: concat x' y
  end.

Notation "x ++ y" := (concat x y)
  : jw_non_empty_list_scope.

(* [forall {A : Type}, NonEmptyList A -> NonEmptyList A] *)
Fixpoint reverse {A : Type} (x : NonEmptyList A) : NonEmptyList A :=
  match x with
  | One  a    => One a
  | Cons a x' => reverse x' ++ One a
  end.

(* Membership, defined by recursion into [Prop]: at [One b] there is one
 * element to be equal to, and at [Cons b x'] either that one or a member
 * of the rest.
 *)
(* [forall {A : Type}, A -> NonEmptyList A -> Prop] *)
Fixpoint Contains {A : Type} (a : A) (x : NonEmptyList A) : Prop :=
  match x with
  | One  b    => a = b
  | Cons b x' => a = b \/ Contains a x'
  end.

Notation "x 'contains_member' a" := (Contains a x)
  : jw_non_empty_list_scope.

Notation "a 'belongs_to' x" := (Contains a x) (only parsing)
  : jw_non_empty_list_scope.

Notation "x 'does_not_contain_member' a" := (~ (Contains a x))
  : jw_non_empty_list_scope.

Notation "a 'does_not_belong_to' x" := (~ (Contains a x)) (only parsing)
  : jw_non_empty_list_scope.

(* [forall {A : Type} {B : Type}, (A -> B) -> NonEmptyList A -> NonEmptyList B] *)
Fixpoint map {A : Type} {B : Type} (f : A -> B) (x : NonEmptyList A)
  : NonEmptyList B :=
  match x with
  | One  a    => One (f a)
  | Cons a x' => f a :: map f x'
  end.

(* The greatest element under [le], with no [Option] around it: every value
 * of this type carries one. [le a b] answers whether [a] may precede [b],
 * as it does for [insert] and [insertion_sort].
 *)
(* [forall {A : Type}, (A -> A -> Bool) -> NonEmptyList A -> A] *)
Fixpoint maximum_of {A : Type} (le : A -> A -> Bool) (x : NonEmptyList A) : A :=
  match x with
  | One  a    => a
  | Cons a x' =>
      match le a (maximum_of le x') with
      | true  => maximum_of le x'
      | false => a
      end
  end.

(* [forall {A : Type}, (A -> A -> Bool) -> NonEmptyList A -> A] *)
Fixpoint minimum_of {A : Type} (le : A -> A -> Bool) (x : NonEmptyList A) : A :=
  match x with
  | One  a    => a
  | Cons a x' =>
      match le a (minimum_of le x') with
      | true  => a
      | false => minimum_of le x'
      end
  end.

(* [x] and [y] are as long as each other, and [tester] passes each element of
 * [x] with the element of [y] at its place. [tester] is bound outside the
 * [fix], so the recursion carries the two lists only.
 *)
(* [forall {A : Type}, (A -> A -> Bool) -> NonEmptyList A -> NonEmptyList A -> Bool] *)
Definition test := fun {A : Type} (tester : A -> A -> Bool) .
  fix go (x : NonEmptyList A) (y : NonEmptyList A) : Bool :=
    match x, y with
    | One a,     One b     => tester a b
    | Cons a x', Cons b y' => (tester a b && go x' y')%bool
    | _,         _         => false
    end.

(* [forall {A : Type}, NonEmptyList A -> NonEmptyList A -> Bool] *)
Abbreviation equivalent := Discernible.equivalent.

(* [forall {A : Type}, NonEmptyList A -> NonEmptyList A -> Bool] *)
Abbreviation discern := Discernible.discern.

Module concatenation. (* concatenation *)

(* concatenation.associativity *)
Theorem associativity
  : forall {A : Type} (x : NonEmptyList A) (y : NonEmptyList A)
      (z : NonEmptyList A),
      (x ++ y) ++ z = x ++ (y ++ z).
Proof.
  intros A x y z.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End concatenation. (* concatenation *)

Module length. (* length *)

Module additivity. (* length.additivity *)

Module over. (* length.additivity.over *)

(* length.additivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (x : NonEmptyList A) (y : NonEmptyList A),
      (|| x ++ y ||) = ((|| x ||) + (|| y ||))%n.
Proof.
  intros A x y.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End over. (* length.additivity.over *)

End additivity. (* length.additivity *)

End length. (* length *)

Module membership. (* membership *)

Module distributivity. (* membership.distributivity *)

Module over. (* membership.distributivity.over *)

(* membership.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (a : A) (x : NonEmptyList A) (y : NonEmptyList A),
      (x ++ y) contains_member a <-> x contains_member a \/ y contains_member a.
Proof.
  intros A a x y.
  match x with | b | b x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    divide et impera.
    + intro h.
      ipso h.
    + intro h.
      ipso h.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match h with | e | h' end.
      * ipso (disjoin (disjoin e, _), _).
      * modus aequans IH, h' |- d.
        match d with | m | m end.
        -- ipso (disjoin (disjoin _, m), _).
        -- ipso (disjoin _, m).
    + intro h.
      match h with | c | m end.
      * match c with | e | m end.
        -- ipso (disjoin e, _).
        -- modus aequans IH, (disjoin m, _) |- h'.
          ipso (disjoin _, h').
      * modus aequans IH, (disjoin _, m) |- h'.
        ipso (disjoin _, h').
Qed.

End over. (* membership.distributivity.over *)

End distributivity. (* membership.distributivity *)

End membership. (* membership *)

Module reversal. (* reversal *)

Module antidistributivity. (* reversal.antidistributivity *)

Module over. (* reversal.antidistributivity.over *)

(* reversal.antidistributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (x : NonEmptyList A) (y : NonEmptyList A),
      reverse (x ++ y) = reverse y ++ reverse x.
Proof.
  intros A x y.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    ipso (concatenation.associativity (reverse y) (reverse x') [a]).
Qed.

End over. (* reversal.antidistributivity.over *)

End antidistributivity. (* reversal.antidistributivity *)

(* reversal.involution *)
Theorem involution
  : forall {A : Type} (x : NonEmptyList A), reverse (reverse x) = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (reversal.antidistributivity.over.concatenation (reverse x') [a]) in |- *.
    simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End reversal. (* reversal *)

Module mapping. (* mapping *)

(* mapping.identity *)
Theorem identity
  : forall (A : Type) (x : NonEmptyList A), map (fun (a : A) . a) x = x.
Proof.
  intros A x.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

(* mapping.composition *)
Theorem composition
  : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C)
      (x : NonEmptyList A),
      map g (map f x) = map (fun (a : A) . g (f a)) x.
Proof.
  intros A B C f g x.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

Module preservation. (* mapping.preservation *)

(* mapping.preservation.membership *)
Theorem membership
  : forall {A : Type} {B : Type} (f : A -> B) (a : A) (x : NonEmptyList A),
      x contains_member a -> (map f x) contains_member f a.
Proof.
  intros A B f a x.
  match x with | b | b x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    intro e.
    leibniz e in |- *.
    quod idem est.
  - simpl in |- *.
    intro h.
    match h with | e | h' end.
    + lemma facto : &f &a = &f &b.
      {
        leibniz e in |- *.
        quod idem est.
      }
      ipso (disjoin facto, _).
    + ipso (disjoin _, (IH h')).
Qed.

End preservation. (* mapping.preservation *)

End mapping. (* mapping *)

Module maximum. (* maximum *)

(* Neither law below has a premise about the list being non-empty, and
 * neither reads a [Some]: the two facts [List]'s pair has to state around
 * an [Option] are stated here about the element itself. The premises that
 * remain are about [le], and the facts read off them are [List]'s, since
 * they are about the comparison rather than about either container.
 *)
(* maximum.bound *)
Theorem bound
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (x : NonEmptyList A) (a : A),
        x contains_member a -> le a (maximum_of le x) = true.
Proof.
  intros A le total transitive x.
  match x with | b | b x' by IH end per NonEmptyList.induction.
  - intros a h.
    simpl in |- *.
    simpl in h.
    leibniz h in |- *.
    ipso (List.comparison.reflexivity total b).
  - intros a h.
    simpl in h.
    simpl in |- *.
    match (le b (maximum_of le x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso s.
      * ipso (IH a m).
    + let proof ha := List.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.comparison.reflexivity total b).
      * ipso (transitive a (maximum_of le x') b (IH a m) ha).
Qed.

(* maximum.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (x : NonEmptyList A),
      x contains_member maximum_of le x.
Proof.
  intros A le x.
  match x with | b | b x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (le b (maximum_of le x')) with end |- s.
    + ipso (disjoin _, IH).
    + ipso (disjoin (refl b), _).
Qed.

End maximum. (* maximum *)

Module minimum. (* minimum *)

(* minimum.bound *)
Theorem bound
  : forall {A : Type} {le : A -> A -> Bool},
      (forall (a : A) (b : A), le a b = true \/ le b a = true) ->
      (forall (a : A) (b : A) (c : A),
        le a b = true -> le b c = true -> le a c = true) ->
      forall (x : NonEmptyList A) (a : A),
        x contains_member a -> le (minimum_of le x) a = true.
Proof.
  intros A le total transitive x.
  match x with | b | b x' by IH end per NonEmptyList.induction.
  - intros a h.
    simpl in |- *.
    simpl in h.
    leibniz h in |- *.
    ipso (List.comparison.reflexivity total b).
  - intros a h.
    simpl in h.
    simpl in |- *.
    match (le b (minimum_of le x')) with end |- s.
    + match h with | e | m end.
      * leibniz e in |- *.
        ipso (List.comparison.reflexivity total b).
      * ipso (transitive b (minimum_of le x') a s (IH a m)).
    + let proof ha := List.comparison.contraposition total s.
      match h with | e | m end.
      * leibniz e in |- *.
        ipso ha.
      * ipso (IH a m).
Qed.

(* minimum.membership *)
Theorem membership
  : forall {A : Type} (le : A -> A -> Bool) (x : NonEmptyList A),
      x contains_member minimum_of le x.
Proof.
  intros A le x.
  match x with | b | b x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    match (le b (minimum_of le x')) with end |- s.
    + ipso (disjoin (refl b), _).
    + ipso (disjoin _, IH).
Qed.

End minimum. (* minimum *)

Module conversion. (* conversion *)

(* [convert.into.list] is a homomorphism, and the three laws below say so for the
 * join, the count and membership. They are the interface to [List]: a
 * statement about a [NonEmptyList] can be moved to the list it converts
 * to, and a [List] law brought back along them.
 *)
Module distributivity. (* conversion.distributivity *)

Module over. (* conversion.distributivity.over *)

(* conversion.distributivity.over.concatenation *)
Theorem concatenation
  : forall {A : Type} (x : NonEmptyList A) (y : NonEmptyList A),
      convert.into.list (x ++ y) = List.concat (convert.into.list x) (convert.into.list y).
Proof.
  intros A x y.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    quod idem est.
Qed.

End over. (* conversion.distributivity.over *)

End distributivity. (* conversion.distributivity *)

(* conversion.length *)
Theorem length
  : forall {A : Type} (x : NonEmptyList A),
      List.length (convert.into.list x) = (|| x ||).
Proof.
  intros A x.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    simpl Nat0.inc, Nat.inc in |- *.
    quod idem est.
Qed.

(* conversion.membership *)
Theorem membership
  : forall {A : Type} (a : A) (x : NonEmptyList A),
      x contains_member a <-> List.Contains a (convert.into.list x).
Proof.
  intros A a x.
  match x with | b | b x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    divide et impera.
    + intro e.
      ipso (disjoin e, _).
    + intro h.
      match h with | e | f end.
      * ipso e.
      * ex f quodlibet.
  - simpl in |- *.
    divide et impera.
    + intro h.
      match h with | e | m end.
      * ipso (disjoin e, _).
      * modus aequans IH, m |- m'.
        ipso (disjoin _, m').
    + intro h.
      match h with | e | m end.
      * ipso (disjoin e, _).
      * modus aequans IH, m |- m'.
        ipso (disjoin _, m').
Qed.

(* The [Option] that [List]'s extrema carry is about emptiness and nothing
 * else: on a list that came from here it is always a [Some], and what it
 * wraps is the answer this type gives outright.
 *)
(* conversion.maximum *)
Theorem maximum
  : forall {A : Type} (le : A -> A -> Bool) (x : NonEmptyList A),
      List.maximum_of le (convert.into.list x) = Some (maximum_of le x).
Proof.
  intros A le x.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    simpl in |- *.
    match (le a (maximum_of le x')) with end |- s; quod idem est.
Qed.

(* conversion.minimum *)
Theorem minimum
  : forall {A : Type} (le : A -> A -> Bool) (x : NonEmptyList A),
      List.minimum_of le (convert.into.list x) = Some (minimum_of le x).
Proof.
  intros A le x.
  match x with | a | a x' by IH end per NonEmptyList.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz IH in |- *.
    simpl in |- *.
    match (le a (minimum_of le x')) with end |- s; quod idem est.
Qed.

End conversion. (* conversion *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall {A : Type} (tester : A -> A -> Bool),
      Discernible tester ->
      forall (x : NonEmptyList A) (y : NonEmptyList A), test tester x y = true <-> x = y.
Proof.
  intros A tester D x y.
  divide et impera.
  - extro &y.
    match &x with | One a | Cons a (x' by IH) end per NonEmptyList.induction.
    + intros y e.
      match &y with | b | b y' end.
      * simpl in &e.
        let proof ra : tester &a &b = true <-> &a = &b := Discernible.reflection &a &b.
        leibniz (modus aequans &ra, &e) in |- *.
        quod idem est.
      * simpl in &e.
        ex &e quodlibet.
    + intros y e.
      match &y with | b | b y' end.
      * simpl in &e.
        ex &e quodlibet.
      * simpl in &e.
        modus aequans (Bool.conjunction.truth.specification _ _), &e |- s.
        match &s with | ea er end.
        let proof ra : tester &a &b = true <-> &a = &b := Discernible.reflection &a &b.
        leibniz (modus aequans &ra, &ea), (&IH &y' &er) in |- *.
        quod idem est.
  - intro e.
    leibniz <- &e in |- *.
    rm &e.
    match &x with | One a | Cons a (x' by IH) end per NonEmptyList.induction.
    + let proof ra : tester &a &a = true <-> &a = &a := Discernible.reflection &a &a.
      ipso (modus aequans &ra, (Identity.reflexivity &a)).
    + let proof ra : tester &a &a = true <-> &a = &a := Discernible.reflection &a &a.
      let proof ta := modus aequans &ra, (Identity.reflexivity &a).
      let proof parts := conjoin &ta, &IH.
      modus aequans
        (Bool.conjunction.truth.specification (&tester &a &a) (test &tester &x' &x')),
        &parts |- whole.
      ipso &whole.
Qed.

End test. (* test *)

(* A list tells its values apart when its elements do. *)
Instance discernible
  : forall {A : Type} {tester : A -> A -> Bool},
      Discernible tester -> Discernible (test tester) :=
  fun (A : Type) (tester : A -> A -> Bool) (D : Discernible tester) .
    ({| Discernible.reflection := test.reflection tester D |}).

End NonEmptyList. (* NonEmptyList *)

Abbreviation NonEmptyList := NonEmptyList.T.

Existing Instance NonEmptyList.discernible.

Export (notations) NonEmptyList.

(* Only a semigroup, where [List] is a monoid: the identity would be an empty
 * non-empty list.
 *)
Instance NonEmptyList_concat_semigroup
  : forall {A : Type}, Semigroup (@NonEmptyList.concat A) :=
  fun (A : Type) .
    ({| Semigroup.associativity := @NonEmptyList.concatenation.associativity A |}).

Instance NonEmptyList_functor
  : Functor NonEmptyList :=
  {| Functor.map         := fun (A : Type) (B : Type) . NonEmptyList.map
   ; Functor.identity    := @NonEmptyList.mapping.identity
   ; Functor.composition := @NonEmptyList.mapping.composition |}.

(* The count is a [Nat], which [Sized] takes as the positive case of a
 * [Nat0]: the class has to admit an empty container, this type
 * never is one.
 *)
Instance NonEmptyList_sized
  : Sized NonEmptyList :=
  {| Sized.cardinality :=
      fun (A : Type) (x : NonEmptyList A) .
        NonEmptyList.length x |}.

Instance NonEmptyList_membership
  : Membership NonEmptyList :=
  {| Membership.Contains := @NonEmptyList.Contains |}.
