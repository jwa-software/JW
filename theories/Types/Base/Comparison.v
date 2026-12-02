(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Comparison. (* Comparison *)

(* The answer of a three-way comparison,
 * read as "the first argument is ... the second".
 *)
Inductive T : Type :=
  | Lt : T
  | Eq : T
  | Gt : T.

Abbreviation Comparison := T.

(* [forall (P : Comparison -> Prop), P Lt -> P Eq -> P Gt -> forall (c : Comparison), P c] *)
Definition induction
  : forall (P : Comparison -> Prop),
      P Lt ->
      P Eq ->
      P Gt ->
      forall (c : Comparison), P c
  := fun (P : Comparison -> Prop)
      (lt : P Lt)
      (eq : P Eq)
      (gt : P Gt)
      (c : Comparison) .
      match c with
      | Lt => lt
      | Eq => eq
      | Gt => gt
      end.

(* [Comparison -> Comparison] *)
Definition transpose := fun (c : Comparison) .
  match c with
  | Lt => Gt
  | Eq => Eq
  | Gt => Lt
  end.

(* [Comparison -> Comparison -> Bool] *)
Definition equal_to := fun (c1 : Comparison) (c2 : Comparison) .
  match c1, c2 with
  | Lt, Lt => true
  | Eq, Eq => true
  | Gt, Gt => true
  | _,  _  => false
  end.

Module transposition. (* transposition *)

(* transposition.involution *)
Theorem involution
  : forall (c : Comparison), transpose (transpose c) = c.
Proof.
  intros c.
  match c with | | | end; simpl in |- *; quod idem est.
Qed.

End transposition. (* transposition *)

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (c1 : Comparison) (c2 : Comparison), equal_to c1 c2 = true <-> c1 = c2.
Proof.
  intros c1 c2.
  match &c1 with | | | end; match &c2 with | | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

End equality. (* equality *)

Instance Comparison_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Comparison. (* Comparison *)

Abbreviation Comparison := Comparison.T.

Existing Instance Comparison.Comparison_comparable.
