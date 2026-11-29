(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianMonoid.
From JW Require Import Algebra.Monoid.
From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Semiring. (* Semiring *)

Class T {A : Type}
        (add : A -> A -> A) (zero : A)
        (mul : A -> A -> A) (one  : A)
        : Prop :=
  { abelian_monoid
    :: AbelianMonoid add zero
  ; monoid
    :: Monoid mul one
  ; distributivity
    : forall (x : A) (y : A) (z : A),
      mul x (add y z) = add (mul x y) (mul x z)
    /\ mul (add y z) x = add (mul y x) (mul z x)
  ; annihilation
    : forall (x : A),
      mul zero x = zero /\ mul x zero = zero }.

Abbreviation Semiring := T.

(* expansion *)
Theorem expansion
  : forall {A : Type} {add : A -> A -> A} {zero : A} {mul : A -> A -> A} {one : A}
      {S : Semiring add zero mul one} (w : A) (x : A) (y : A) (z : A),
      mul (add w x) (add y z) = add (add (mul w y) (mul w z)) (add (mul x y) (mul x z)).
Proof.
  intros A add zero mul one S w x y z.
  match (distributivity (&add &y &z) &w &x) with | _ r end.
  match (distributivity &w &y &z) with | v _ end.
  match (distributivity &x &y &z) with | u _ end.
  leibniz &r, &v, &u in |- *.
  quod idem est.
Qed.

End Semiring. (* Semiring *)

Abbreviation Semiring := Semiring.T.

(* A [::] field is an instance only where its module is imported;
 * these lines make each one an instance wherever this file is.
 *)
#[export] Existing Instance Semiring.abelian_monoid.
#[export] Existing Instance Semiring.monoid.
