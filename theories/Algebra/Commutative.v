(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Semigroup.
From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Commutative. (* Commutative *)

Class T {A : Type} (op : A -> A -> A) : Prop :=
  { commutativity
    : forall (x : A) (y : A), op x y = op y x }.

Abbreviation Commutative := T.

(* Inside [left] and [right] the field is written [Commutative.commutativity],
 * so that it never reads as the law being proved.
 *)
Module left. (* left *)

(* left.commutativity *)
Theorem commutativity
  : forall {A : Type} {op : A -> A -> A} {S : Semigroup op} {C : Commutative op}
      (x : A) (y : A) (z : A),
      op x (op y z) = op y (op x z).
Proof.
  intros A op S C x y z.
  leibniz
    <- (Semigroup.associativity &x &y &z),
    (Commutative.commutativity &x &y),
    (Semigroup.associativity &y &x &z)
    in |- *.
  quod idem est.
Qed.

End left. (* left *)

Module right. (* right *)

(* right.commutativity *)
Theorem commutativity
  : forall {A : Type} {op : A -> A -> A} {S : Semigroup op} {C : Commutative op}
      (x : A) (y : A) (z : A),
      op (op x y) z = op (op x z) y.
Proof.
  intros A op S C x y z.
  leibniz
    (Semigroup.associativity &x &y &z),
    (Commutative.commutativity &y &z),
    <- (Semigroup.associativity &x &z &y)
    in |- *.
  quod idem est.
Qed.

End right. (* right *)

(* Four operands in two pairs trade their inner members: the medial law. *)
(* interchange *)
Theorem interchange
  : forall {A : Type} {op : A -> A -> A} {S : Semigroup op} {C : Commutative op}
      (w : A) (x : A) (y : A) (z : A),
      op (op w x) (op y z) = op (op w y) (op x z).
Proof.
  intros A op S C w x y z.
  leibniz
    (Semigroup.associativity &w &x (&op &y &z)),
    (left.commutativity &x &y &z),
    <- (Semigroup.associativity &w &y (&op &x &z))
    in |- *.
  quod idem est.
Qed.

End Commutative. (* Commutative *)

Abbreviation Commutative := Commutative.T.
