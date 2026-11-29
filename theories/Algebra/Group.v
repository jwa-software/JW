(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Cancellative.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semigroup.
From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Group. (* Group *)

Class T {A : Type} (op : A -> A -> A) (identity : A) (inverse : A -> A) : Prop :=
  { monoid
    :: Monoid op identity
  ; inverse
    : forall (x : A), op (inverse x) x = identity /\ op x (inverse x) = identity }.

Abbreviation Group := T.

(* An operand and its inverse, side by side, leave the other operand alone;
 * [outer] and [inner] say where the inverse stands.
 *)
Module cancellation. (* cancellation *)

Module left. (* cancellation.left *)

(* cancellation.left.outer *)
Theorem outer
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op (inv x) (op x y) = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | l _ end.
  match (Monoid.identity &y) with | i _ end.
  leibniz <- (Semigroup.associativity (&inv &x) &x &y), &l, &i in |- *.
  quod idem est.
Qed.

(* cancellation.left.inner *)
Theorem inner
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op x (op (inv x) y) = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | _ r end.
  match (Monoid.identity &y) with | i _ end.
  leibniz <- (Semigroup.associativity &x (&inv &x) &y), &r, &i in |- *.
  quod idem est.
Qed.

End left. (* cancellation.left *)

Module right. (* cancellation.right *)

(* cancellation.right.outer *)
Theorem outer
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op (op y x) (inv x) = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | _ r end.
  match (Monoid.identity &y) with | _ i end.
  leibniz (Semigroup.associativity &y &x (&inv &x)), &r, &i in |- *.
  quod idem est.
Qed.

(* cancellation.right.inner *)
Theorem inner
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op (op y (inv x)) x = y.
Proof.
  intros A op e inv G x y.
  match (inverse &x) with | l _ end.
  match (Monoid.identity &y) with | _ i end.
  leibniz (Semigroup.associativity &y (&inv &x) &x), &l, &i in |- *.
  quod idem est.
Qed.

End right. (* cancellation.right *)

End cancellation. (* cancellation *)

(* The field of [Cancellative], so that every group is an instance of it. *)
(* cancellativity *)
Theorem cancellativity
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A) (z : A),
      (op x y = op x z -> y = z) /\ (op x y = op z y -> x = z).
Proof.
  intros A op e inv G x y z.
  divide et impera.
  - intro h.
    leibniz
      <- (cancellation.left.outer &x &y),
      &h,
      (cancellation.left.outer &x &z)
      in |- *.
    quod idem est.
  - intro h.
    leibniz
      <- (cancellation.right.outer &y &x),
      &h,
      (cancellation.right.outer &y &z)
      in |- *.
    quod idem est.
Qed.

Module solution. (* solution *)

(* solution.left *)
Theorem left
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (a : A) (x : A) (b : A),
      op a x = b <-> x = op (inv a) b.
Proof.
  intros A op e inv G a x b.
  divide et impera.
  - intro h.
    leibniz <- &h, (cancellation.left.outer &a &x) in |- *.
    quod idem est.
  - intro h.
    leibniz &h in |- *.
    ipso (cancellation.left.inner &a &b).
Qed.

(* solution.right *)
Theorem right
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (a : A) (x : A) (b : A),
      op x a = b <-> x = op b (inv a).
Proof.
  intros A op e inv G a x b.
  divide et impera.
  - intro h.
    leibniz <- &h, (cancellation.right.outer &a &x) in |- *.
    quod idem est.
  - intro h.
    leibniz &h in |- *.
    ipso (cancellation.right.inner &a &b).
Qed.

End solution. (* solution *)

Module inversion. (* inversion *)

Module uniqueness. (* inversion.uniqueness *)

(* [x] is [op (op x y) (inv y)], which is [op e (inv y)]. *)
(* inversion.uniqueness.left *)
Theorem left
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      {x : A} {y : A},
      op x y = e -> x = inv y.
Proof.
  intros A op e inv G x y h.
  leibniz <- (cancellation.right.outer &y &x), &h in |- *.
  match (Monoid.identity (&inv &y)) with | i _ end.
  ipso &i.
Qed.

(* [y] is [op (inv x) (op x y)], which is [op (inv x) e]. *)
(* inversion.uniqueness.right *)
Theorem right
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      {x : A} {y : A},
      op x y = e -> y = inv x.
Proof.
  intros A op e inv G x y h.
  leibniz <- (cancellation.left.outer &x &y), &h in |- *.
  match (Monoid.identity (&inv &x)) with | _ i end.
  ipso &i.
Qed.

End uniqueness. (* inversion.uniqueness *)

(* A one-sided inverse is an inverse from both sides. *)
(* inversion.symmetry *)
Theorem symmetry
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      op x y = e <-> op y x = e.
Proof.
  intros A op e inv G x y.
  divide et impera.
  - intro h.
    leibniz (inversion.uniqueness.left &h) in |- *.
    match (inverse &y) with | _ r end.
    ipso &r.
  - intro h.
    leibniz (inversion.uniqueness.left &h) in |- *.
    match (inverse &x) with | _ r end.
    ipso &r.
Qed.

(* inversion.involution *)
Theorem involution
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A),
      inv (inv x) = x.
Proof.
  intros A op e inv G x.
  match (inverse &x) with | l _ end.
  ipso (Identity.symmetry (inversion.uniqueness.right &l)).
Qed.

(* inversion.identity *)
Theorem identity
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv},
      inv e = e.
Proof.
  intros A op e inv G.
  match (Monoid.identity &e) with | l _ end.
  ipso (Identity.symmetry (inversion.uniqueness.right &l)).
Qed.

(* inversion.injectivity *)
Theorem injectivity
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      {x : A} {y : A},
      inv x = inv y -> x = y.
Proof.
  intros A op e inv G x y h.
  leibniz <- (inversion.involution &x), &h, (inversion.involution &y) in |- *.
  quod idem est.
Qed.

(* inversion.triviality *)
Theorem triviality
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A),
      inv x = e <-> x = e.
Proof.
  intros A op e inv G x.
  divide et impera.
  - intro h.
    leibniz <- (inversion.involution &x), &h in |- *.
    ipso inversion.identity.
  - intro h.
    leibniz &h in |- *.
    ipso inversion.identity.
Qed.

(* [op (op x y) (op (inv y) (inv x))] is [e], so the second factor is the
 * inverse of the first.
 *)
(* inversion.antidistributivity *)
Theorem antidistributivity
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} {G : Group op e inv}
      (x : A) (y : A),
      inv (op x y) = op (inv y) (inv x).
Proof.
  intros A op e inv G x y.
  lemma product : &op (&op &x &y) (&op (&inv &y) (&inv &x)) = &e.
  {
    match (inverse &y) with | _ r end.
    match (Monoid.identity (&inv &x)) with | i _ end.
    match (inverse &x) with | _ s end.
    leibniz (Semigroup.reassociation &x &y (&inv &y) (&inv &x)), &r, &i, &s in |- *.
    quod idem est.
  }
  ipso (Identity.symmetry (inversion.uniqueness.right &product)).
Qed.

End inversion. (* inversion *)

End Group. (* Group *)

Abbreviation Group := Group.T.

(* A [::] field is an instance only where its module is imported;
 * this line makes it one wherever this file is.
 *)
#[export] Existing Instance Group.monoid.

Instance Group_cancellative
  : forall {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A},
      Group op e inv -> Cancellative op :=
  fun {A : Type} {op : A -> A -> A} {e : A} {inv : A -> A} (G : Group op e inv) .
    ({| Cancellative.cancellation := Group.cancellativity |}).
