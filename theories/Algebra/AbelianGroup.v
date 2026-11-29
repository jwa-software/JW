(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianMonoid.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Group.
From JW Require Import Core.All.
From JW Require Import Core.Class.

Module AbelianGroup. (* AbelianGroup *)

Class T {A : Type} (op : A -> A -> A) (identity : A) (inverse : A -> A) : Prop :=
  { group
    :: Group op identity inverse
  ; commutative
    :: Commutative op }.

Abbreviation AbelianGroup := T.

Module inversion. (* inversion *)

(* inversion.distributivity *)
Theorem distributivity
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : AbelianGroup op e inv}
      (x : A) (y : A),
      inv (op x y) = op (inv x) (inv y).
Proof.
  intros A op e inv G x y.
  leibniz
    (Group.inversion.antidistributivity &x &y),
    (Commutative.commutativity (&inv &y) (&inv &x))
    in |- *.
  quod idem est.
Qed.

End inversion. (* inversion *)

End AbelianGroup. (* AbelianGroup *)

Abbreviation AbelianGroup := AbelianGroup.T.

(* A [::] field is an instance only where its module is imported;
 * these lines make each one an instance wherever this file is.
 *)
#[export] Existing Instance AbelianGroup.group.
#[export] Existing Instance AbelianGroup.commutative.

Instance AbelianGroup_abelian_monoid
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A},
      AbelianGroup op e inv -> AbelianMonoid op e :=
  fun {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} (G : AbelianGroup op e inv) .
    ({| AbelianMonoid.monoid      := Group.monoid
      ; AbelianMonoid.commutative := AbelianGroup.commutative |}).
