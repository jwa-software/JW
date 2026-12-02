(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Tactics.Equation.
From JW Require Import Tactics.Modus.
From JW Require Import Types.Base.Bool.

Module Comparable. (* Comparable *)

(* A type whose values [equal_to] tells apart: it answers [true] exactly when
 * the two are equal.
 *)
Class T (A : Type) : Type :=
  { equal_to
    : A -> A -> Bool
  ; reflection
    : forall (a : A) (b : A),
      equal_to a b = true <-> a = b }.

Abbreviation Comparable := T.

Module equality. (* equality *)

(* equality.reflexivity *)
Theorem reflexivity
  : forall {A : Type} {C : Comparable A} (a : A),
      Comparable.equal_to a a = true.
Proof.
  intros A C a.
  ipso (modus aequans (Comparable.reflection &a &a), (Identity.reflexivity &a)).
Qed.

(* equality.refutation *)
Theorem refutation
  : forall {A : Type} {C : Comparable A} (a : A) (b : A),
      Comparable.equal_to a b = false <-> ~ (a = b).
Proof.
  intros A C a b.
  let proof r := Comparable.reflection &a &b.
  match (Comparable.equal_to &a &b) with | | end.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro n.
      ex (&n (modus aequans &r, (Identity.reflexivity true))) quodlibet.
  - divide et impera.
    + intro e.
      simpl (~ _) in |- *.
      intro h.
      let proof t := modus aequans &r, &h.
      ex &t quodlibet.
    + intro n.
      quod idem est.
Qed.

(* equality.symmetry *)
Theorem symmetry
  : forall {A : Type} {C : Comparable A} (a : A) (b : A),
      Comparable.equal_to a b = Comparable.equal_to b a.
Proof.
  intros A C a b.
  let proof forth := Comparable.reflection &a &b.
  let proof back := Comparable.reflection &b &a.
  match (Comparable.equal_to &a &b) with | | end; match (Comparable.equal_to &b &a) with | | end.
  - quod idem est.
  - let proof ab := modus aequans &forth, (Identity.reflexivity true).
    let proof t := modus aequans &back, (symm &ab).
    ex &t quodlibet.
  - let proof ba := modus aequans &back, (Identity.reflexivity true).
    let proof t := modus aequans &forth, (symm &ba).
    ex &t quodlibet.
  - quod idem est.
Qed.

End equality. (* equality *)

End Comparable. (* Comparable *)

Abbreviation Comparable := Comparable.T.

(* [Bool] is the type [equal_to] answers in, so its file stands below this one
 * and its instance is declared here.
 *)
#[export] Instance Bool_comparable
  : Comparable Bool :=
  {| Comparable.equal_to := Bool.equal_to
   ; Comparable.reflection := Bool.equality.reflection |}.
