(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Magma.
From JW Require Import Core.All.

Module Semigroup. (* Semigroup *)

Class T {A : Type} (op : A -> A -> A) : Prop :=
  { magma
    :: Magma op
  ; associativity
    : forall (x : A) (y : A) (z : A), op (op x y) z = op x (op y z) }.

Abbreviation Semigroup := T.

(* reassociation *)
Theorem reassociation
  : forall {A : Type} {op : A -> A -> A} {S : Semigroup op} (w : A) (x : A) (y : A) (z : A),
      op (op w x) (op y z) = op w (op (op x y) z).
Proof.
  intros A op S w x y z.
  leibniz
    (associativity &w &x (&op &y &z)),
    <- (associativity &x &y &z)
    in |- *.
  quod idem est.
Qed.

End Semigroup. (* Semigroup *)

Abbreviation Semigroup := Semigroup.T.

#[export] Existing Instance Semigroup.magma.
