(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianGroup.
From JW Require Import Algebra.Group.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semiring.
From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Ring. (* Ring *)

Class T {A : Type}
        (add : A -> A -> A) (zero : A) (negate : A -> A)
        (mul : A -> A -> A) (one : A)
        : Prop :=
  { abelian_group
    :: AbelianGroup add zero negate
  ; monoid
    :: Monoid mul one
  ; distributivity
    : forall (x : A) (y : A) (z : A),
      mul x (add y z) = add (mul x y) (mul x z)
    /\ mul (add y z) x = add (mul y x) (mul z x) }.

Abbreviation Ring := T.

(* The field of [Semiring], so that every ring is an instance of it:
 * [mul zero x] is [mul (add zero zero) x], twice itself, and the only
 * value that is twice itself in a group is its identity.
 *)
(* annihilation *)
Theorem annihilation
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      mul zero x = zero /\ mul x zero = zero.
Proof.
  intros A add zero negate mul one R x.
  match (Monoid.identity (op := &add) &zero) with | z _ end.
  match (distributivity &x &zero &zero) with | l r end.
  leibniz &z in l.
  leibniz &z in r.
  divide et impera.
  - ipso (Monoid.identity.criterion.idempotence (Identity.symmetry &r)).
  - ipso (Monoid.identity.criterion.idempotence (Identity.symmetry &l)).
Qed.

(* [x] is [mul one x], which is [mul zero x], which is [zero]. *)
(* triviality *)
Theorem triviality
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      one = zero -> x = zero.
Proof.
  intros A add zero negate mul one R x h.
  match (Monoid.identity (op := &mul) &x) with | l _ end.
  leibniz <- &l, &h in |- *.
  match (annihilation &x) with | a _ end.
  ipso &a.
Qed.

Module multiplication. (* multiplication *)

Module left. (* multiplication.left *)

(* [add (mul x y) (mul (negate x) y)] is [mul zero y], so the second
 * summand is the inverse of the first.
 *)
(* multiplication.left.negation *)
Theorem negation
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul (negate x) y = negate (mul x y).
Proof.
  intros A add zero negate mul one R x y.
  lemma sum : &add (&mul &x &y) (&mul (&negate &x) &y) = &zero.
  {
    match (distributivity &y &x (&negate &x)) with | _ d end.
    match (Group.inverse (op := &add) &x) with | _ i end.
    match (annihilation &y) with | a _ end.
    leibniz <- &d, &i, &a in |- *.
    quod idem est.
  }
  ipso (Group.inversion.uniqueness.right &sum).
Qed.

End left. (* multiplication.left *)

Module right. (* multiplication.right *)

(* multiplication.right.negation *)
Theorem negation
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul x (negate y) = negate (mul x y).
Proof.
  intros A add zero negate mul one R x y.
  lemma sum : &add (&mul &x &y) (&mul &x (&negate &y)) = &zero.
  {
    match (distributivity &x &y (&negate &y)) with | d _ end.
    match (Group.inverse (op := &add) &y) with | _ i end.
    match (annihilation &x) with | _ a end.
    leibniz <- &d, &i, &a in |- *.
    quod idem est.
  }
  ipso (Group.inversion.uniqueness.right &sum).
Qed.

End right. (* multiplication.right *)

Module distributivity. (* multiplication.distributivity *)

Module over. (* multiplication.distributivity.over *)

(* Both sides in one law, as [distributivity] has them: each side needs the
 * negation law of the other.
 *)
(* multiplication.distributivity.over.difference *)
Theorem difference
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one}
      (x : A) (y : A) (z : A),
      mul x (add y (negate z)) = add (mul x y) (negate (mul x z))
      /\ mul (add y (negate z)) x = add (mul y x) (negate (mul z x)).
Proof.
  intros A add zero negate mul one R x y z.
  match (distributivity &x &y (&negate &z)) with | l r end.
  divide et impera.
  - leibniz &l, (multiplication.right.negation &x &z) in |- *.
    quod idem est.
  - leibniz &r, (multiplication.left.negation &z &x) in |- *.
    quod idem est.
Qed.

End over. (* multiplication.distributivity.over *)

End distributivity. (* multiplication.distributivity *)

Module negation. (* multiplication.negation *)

(* multiplication.negation.double *)
Theorem double
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A) (y : A),
      mul (negate x) (negate y) = mul x y.
Proof.
  intros A add zero negate mul one R x y.
  leibniz
    (multiplication.left.negation &x (&negate &y)),
    (multiplication.right.negation &x &y),
    (Group.inversion.involution (op := &add) (&mul &x &y))
    in |- *.
  quod idem est.
Qed.

(* multiplication.negation.identity *)
Theorem identity
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one},
      mul (negate one) (negate one) = one.
Proof.
  intros A add zero negate mul one R.
  leibniz (multiplication.negation.double &one &one) in |- *.
  match (Monoid.identity (op := &mul) &one) with | l _ end.
  ipso &l.
Qed.

End negation. (* multiplication.negation *)

End multiplication. (* multiplication *)

Module negation. (* negation *)

Module specification. (* negation.specification *)

(* negation.specification.left *)
Theorem left
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      negate x = mul (negate one) x.
Proof.
  intros A add zero negate mul one R x.
  leibniz (multiplication.left.negation &one &x) in |- *.
  match (Monoid.identity (op := &mul) &x) with | l _ end.
  leibniz &l in |- *.
  quod idem est.
Qed.

(* negation.specification.right *)
Theorem right
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A} {R : Ring add zero negate mul one} (x : A),
      negate x = mul x (negate one).
Proof.
  intros A add zero negate mul one R x.
  leibniz (multiplication.right.negation &x &one) in |- *.
  match (Monoid.identity (op := &mul) &x) with | _ r end.
  leibniz &r in |- *.
  quod idem est.
Qed.

End specification. (* negation.specification *)

End negation. (* negation *)

End Ring. (* Ring *)

Abbreviation Ring := Ring.T.

(* A [::] field is an instance only where its module is imported;
 * these lines make each one an instance wherever this file is.
 *)
#[export] Existing Instance Ring.abelian_group.
#[export] Existing Instance Ring.monoid.

Instance Ring_semiring
  : forall {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
      {mul : A -> A -> A} {one : A},
      Ring add zero negate mul one -> Semiring add zero mul one :=
  fun {A : Type} {add : A -> A -> A} {zero : A} {negate : A -> A}
    {mul : A -> A -> A} {one : A} (R : Ring add zero negate mul one) .
    ({| Semiring.abelian_monoid := AbelianGroup_abelian_monoid Ring.abelian_group
      ; Semiring.monoid         := Ring.monoid
      ; Semiring.distributivity := Ring.distributivity
      ; Semiring.annihilation   := Ring.annihilation |}).
