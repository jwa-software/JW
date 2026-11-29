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

Module exchange. (* exchange *)

(* exchange.left *)
Theorem left
  : forall {A : Type} {op : A -> A -> A} {S : Semigroup op} {C : Commutative op}
      (x : A) (y : A) (z : A),
      op x (op y z) = op y (op x z).
Proof.
  intros A op S C x y z.
  leibniz
    <- (Semigroup.associativity &x &y &z),
    (commutativity &x &y),
    (Semigroup.associativity &y &x &z)
    in |- *.
  quod idem est.
Qed.

(* exchange.right *)
Theorem right
  : forall {A : Type} {op : A -> A -> A} {S : Semigroup op} {C : Commutative op}
      (x : A) (y : A) (z : A),
      op (op x y) z = op (op x z) y.
Proof.
  intros A op S C x y z.
  leibniz
    (Semigroup.associativity &x &y &z),
    (commutativity &y &z),
    <- (Semigroup.associativity &x &z &y)
    in |- *.
  quod idem est.
Qed.

End exchange. (* exchange *)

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
    (exchange.left &x &y &z),
    <- (Semigroup.associativity &w &y (&op &x &z))
    in |- *.
  quod idem est.
Qed.

End Commutative. (* Commutative *)

Abbreviation Commutative := Commutative.T.
