(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.Base.Unit.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Former.Option.
From JW Require Import Types.Former.Product.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.

Module Array. (* Array *)

(* [Array] is the name programs give [List.Fixed]. Each name below is that
 * type's own given again, an abbreviation of its operation or an alias of its
 * module, so a law or an instance of the one is a law or an instance of the
 * other.
 *)
Abbreviation T := List.Fixed.T.

Abbreviation Array := T.

Abbreviation map := List.Fixed.map.

Abbreviation get := List.Fixed.get.

Abbreviation equal_to := List.Fixed.equal_to.

Module Plus := List.Fixed.Plus.

Module convert := List.Fixed.convert.

Module conversion := List.Fixed.conversion.

Module mapping := List.Fixed.mapping.

Module equality := List.Fixed.equality.

Module make. (* make *)

(* make.plus *)
(* [forall {A : Type} (k : Nat), A -> List.Fixed.Plus k A] *)
Fixpoint plus {A : Type} (k : Nat) (a : A) : List.Fixed.Plus k A :=
  match k return List.Fixed.Plus k A with
  | Nat.One          => Product.introduction a Unit.introduction
  | Nat.Successor k' => Product.introduction a (plus k' a)
  end.

End make. (* make *)

(* [n] copies of [a]. *)
(* make *)
(* [forall (n : Nat0) {A : Type}, A -> Array n A] *)
Definition make
  : forall (n : Nat0) {A : Type}, A -> Array n A
  := fun (n : Nat0) {A : Type} (a : A) .
       match n return Array n A with
       | Nat0.Zero       => Unit.introduction
       | Nat0.Positive k => make.plus k a
       end.

Module set. (* set *)

(* set.plus *)
(* [forall {A : Type} {k : Nat}, List.Fixed.Plus k A -> Nat0 -> A -> List.Fixed.Plus k A] *)
Fixpoint plus {A : Type} {k : Nat}
  : List.Fixed.Plus k A -> Nat0 -> A -> List.Fixed.Plus k A :=
  match k return List.Fixed.Plus k A -> Nat0 -> A -> List.Fixed.Plus k A with
  | Nat.One          =>
      fun (x : Product A Unit) (i : Nat0) (b : A) .
        match x with
        | Product.introduction a u =>
            match i with
            | Nat0.Zero       => Product.introduction b u
            | Nat0.Positive _ => Product.introduction a u
            end
        end
  | Nat.Successor k' =>
      fun (x : Product A (List.Fixed.Plus k' A)) (i : Nat0) (b : A) .
        match x with
        | Product.introduction a x' =>
            match i with
            | Nat0.Zero                        => Product.introduction b x'
            | Nat0.Positive Nat.One            =>
                Product.introduction a (plus (k := k') x' Nat0.Zero b)
            | Nat0.Positive (Nat.Successor i') =>
                Product.introduction a (plus (k := k') x' i' b)
            end
        end
  end.

End set. (* set *)

(* [x] with the element at place [i] made [b]; past the end, [x] itself. *)
(* set *)
(* [forall {n : Nat0} {A : Type}, Array n A -> Nat0 -> A -> Array n A] *)
Definition set
  : forall {n : Nat0} {A : Type}, Array n A -> Nat0 -> A -> Array n A
  := fun {n : Nat0} {A : Type} .
       match n return Array n A -> Nat0 -> A -> Array n A with
       | Nat0.Zero       => fun (x : Unit) (_ : Nat0) (_ : A) . x
       | Nat0.Positive k => set.plus (k := k)
       end.

Module making. (* making *)

Module plus. (* making.plus *)

(* making.plus.conversion *)
Lemma conversion
  : forall {A : Type} (k : Nat) (a : A),
      List.Fixed.Plus.convert.into.list (make.plus k a) = List.replicate_positive k a.
Proof.
  intros A k a.
  match k with | | k' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

End plus. (* making.plus *)

(* making.conversion *)
Theorem conversion
  : forall (n : Nat0) {A : Type} (a : A),
      List.Fixed.convert.into.list (make n a) = List.replicate n a.
Proof.
  intros n A a.
  match &n with | | k end.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    ipso (making.plus.conversion &k &a).
Qed.

End making. (* making *)

Module setting. (* setting *)

Module plus. (* setting.plus *)

(* setting.plus.retrieval *)
Lemma retrieval
  : forall {A : Type} (k : Nat) (x : List.Fixed.Plus k A) (i : Nat0) (b : A),
      List.nth (List.Fixed.Plus.convert.into.list (set.plus x i b)) i
      = Option.map (fun (_ : A) . b) (List.nth (List.Fixed.Plus.convert.into.list x) i).
Proof.
  intros A k.
  match k with | | k' by IH end per Nat.induction.
  - intros x i b.
    match &x with | a u end.
    match &i with | | p end.
    + simpl in |- *.
      quod idem est.
    + match &p with | | p' end.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        quod idem est.
  - intros x i b.
    match &x with | a x' end.
    match &i with | | p end.
    + simpl in |- *.
      quod idem est.
    + match &p with | | p' end.
      * simpl in |- *.
        ipso (&IH &x' Nat0.Zero &b).
      * simpl in |- *.
        ipso (&IH &x' (Nat0.Positive &p') &b).
Qed.

(* setting.plus.independence *)
Lemma independence
  : forall {A : Type} (k : Nat) (x : List.Fixed.Plus k A) (i : Nat0) (j : Nat0) (b : A),
      ~ (i = j) ->
      List.nth (List.Fixed.Plus.convert.into.list (set.plus x i b)) j
      = List.nth (List.Fixed.Plus.convert.into.list x) j.
Proof.
  intros A k.
  match k with | | k' by IH end per Nat.induction.
  - intros x i j b ne.
    match &x with | a u end.
    match &i with | | p end; match &j with | | q end.
    + ex (&ne (Identity.reflexivity _)) quodlibet.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
    + simpl in |- *.
      quod idem est.
  - intros x i j b ne.
    match &x with | a x' end.
    match &i with | | p end; match &j with | | q end.
    + ex (&ne (Identity.reflexivity _)) quodlibet.
    + simpl in |- *.
      quod idem est.
    + match &p with | | p' end; simpl in |- *; quod idem est.
    + match &p with | | p' end; match &q with | | q' end.
      * ex (&ne (Identity.reflexivity _)) quodlibet.
      * simpl in |- *.
        lemma d : ~ (Nat0.Zero = Nat0.Positive &q').
        {
          intro e.
          ex &e quodlibet.
        }
        ipso (&IH &x' Nat0.Zero (Nat0.Positive &q') &b &d).
      * simpl in |- *.
        lemma d : ~ (Nat0.Positive &p' = Nat0.Zero).
        {
          intro e.
          ex &e quodlibet.
        }
        ipso (&IH &x' (Nat0.Positive &p') Nat0.Zero &b &d).
      * simpl in |- *.
        lemma d : ~ (Nat0.Positive &p' = Nat0.Positive &q').
        {
          intro e.
          ipso (&ne (congru (fun (m : Nat0) . Nat0.increment m), &e)).
        }
        ipso (&IH &x' (Nat0.Positive &p') (Nat0.Positive &q') &b &d).
Qed.

End plus. (* setting.plus *)

(* setting.retrieval *)
Theorem retrieval
  : forall {n : Nat0} {A : Type} (x : Array n A) (i : Nat0) (b : A),
      get (set x i b) i = Option.map (fun (_ : A) . b) (get x i).
Proof.
  intros n A x i b.
  match &n with | | k end.
  - simpl get, set, List.Fixed.convert.into.list in |- *.
    simpl in |- *.
    quod idem est.
  - simpl get, set, List.Fixed.convert.into.list in |- *.
    ipso (setting.plus.retrieval &k &x &i &b).
Qed.

(* setting.independence *)
Theorem independence
  : forall {n : Nat0} {A : Type} (x : Array n A) (i : Nat0) (j : Nat0) (b : A),
      ~ (i = j) -> get (set x i b) j = get x j.
Proof.
  intros n A x i j b ne.
  match &n with | | k end.
  - simpl get, set, List.Fixed.convert.into.list in |- *.
    simpl in |- *.
    quod idem est.
  - simpl get, set, List.Fixed.convert.into.list in |- *.
    ipso (setting.plus.independence &k &x &i &j &b &ne).
Qed.

End setting. (* setting *)

End Array. (* Array *)

Abbreviation Array := Array.T.
