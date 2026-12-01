(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semigroup.
From JW Require Import Core.All.
From JW Require Import Data.Collection.List.
From JW Require Import Data.Number.Nat.
From JW Require Import Data.Number.Nat0.

(* The power of an element under an operation: [x] combined with itself a
 * number of times. The operation is an argument, since one type can carry
 * several, and the laws take the class it must belong to. Each count is
 * named by the key of its type.
 *)
Module Power. (* Power *)

(* [x] combined with itself [k] times, [k] counted from one, so no identity
 * is needed.
 *)
(* [forall {A : Type}, (A -> A -> A) -> Nat -> A -> A] *)
Fixpoint n {A : Type} (op : A -> A -> A) (k : Nat) (x : A) : A :=
  match k with
  | Nat.One          => x
  | Nat.Successor k' => op x (n op k' x)
  end.

Module n. (* Power.n *)

(* Power.n.identity *)
Theorem identity
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (k : Nat),
      n op k e = e.
Proof.
  intros A op e M k.
  match k with | | k' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    match (Monoid.identity &e) with | l _ end.
    ipso &l.
Qed.

Module exponent. (* Power.n.exponent *)

(* Power.n.exponent.addition *)
Theorem addition
  : forall {A : Type} {op : A -> A -> A} {Sg : Semigroup op} (x : A) (a : Nat) (b : Nat),
      op (n op a x) (n op b x) = n op (a + b)%n x.
Proof.
  intros A op Sg x a b.
  match a with | | a' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Semigroup.associativity &x (n &op &a' &x) (n &op &b &x)), &IH in |- *.
    quod idem est.
Qed.

(* Power.n.exponent.multiplication *)
Theorem multiplication
  : forall {A : Type} {op : A -> A -> A} {Sg : Semigroup op} (x : A) (a : Nat) (b : Nat),
      n op b (n op a x) = n op (a * b)%n x.
Proof.
  intros A op Sg x a b.
  match b with | | b' by IH end per Nat.induction.
  - leibniz (Nat.multiplication.commutativity &a Nat.One) in |- *.
    simpl in |- *.
    quod idem est.
  - leibniz (Nat.multiplication.commutativity &a (Nat.Successor &b')) in |- *.
    simpl in |- *.
    leibniz (Nat.multiplication.commutativity &b' &a), &IH in |- *.
    ipso (addition &x &a (&a * &b')%n).
Qed.

End exponent. (* Power.n.exponent *)

(* Power.n.distributivity *)
Theorem distributivity
  : forall {A : Type} {op : A -> A -> A} {Sg : Semigroup op} {C : Commutative op}
      (x : A) (y : A) (a : Nat),
      n op a (op x y) = op (n op a x) (n op a y).
Proof.
  intros A op Sg C x y a.
  match a with | | a' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    ipso (Commutative.interchange &x &y (n &op &a' &x) (n &op &a' &y)).
Qed.

(* Power.n.idempotence *)
Theorem idempotence
  : forall {A : Type} {op : A -> A -> A} {I : Idempotent op} (x : A) (a : Nat),
      n op a x = x.
Proof.
  intros A op I x a.
  match a with | | a' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    ipso (Idempotent.idempotence &x).
Qed.

(* Power.n.replication *)
Theorem replication
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : Nat),
      n op a x = List.fold_right op e (List.replicate_positive a x).
Proof.
  intros A op e M x a.
  match a with | | a' by IH end per Nat.induction.
  - simpl in |- *.
    match (Monoid.identity &x) with | _ r end.
    ipso (Identity.symmetry &r).
  - simpl in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

End n. (* Power.n *)

(* [x] combined with itself [k] times, [k] counted from zero, and [e] at
 * [0], so a monoid is needed.
 *)
(* [forall {A : Type}, (A -> A -> A) -> A -> Nat0 -> A -> A] *)
Definition n0 := fun {A : Type} (op : A -> A -> A) (e : A) (k : Nat0) (x : A) .
  match k with
  | Nat0.Zero       => e
  | Nat0.Positive p => n op p x
  end.

Module n0. (* Power.n0 *)

(* Power.n0.identity *)
Theorem identity
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (k : Nat0),
      n0 op e k e = e.
Proof.
  intros A op e M k.
  match k with | | p end; simpl in |- *.
  - quod idem est.
  - ipso (n.identity &p).
Qed.

Module exponent. (* Power.n0.exponent *)

(* Power.n0.exponent.addition *)
Theorem addition
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : Nat0)
      (b : Nat0),
      op (n0 op e a x) (n0 op e b x) = n0 op e (a + b)%n0 x.
Proof.
  intros A op e M x a b.
  match a with | | p end; match b with | | q end; simpl in |- *.
  - match (Monoid.identity &e) with | l _ end.
    ipso &l.
  - match (Monoid.identity (n &op &q &x)) with | l _ end.
    ipso &l.
  - match (Monoid.identity (n &op &p &x)) with | _ r end.
    ipso &r.
  - ipso (n.exponent.addition &x &p &q).
Qed.

(* Power.n0.exponent.multiplication *)
Theorem multiplication
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : Nat0)
      (b : Nat0),
      n0 op e b (n0 op e a x) = n0 op e (a * b)%n0 x.
Proof.
  intros A op e M x a b.
  match a with | | p end; match b with | | q end; simpl in |- *.
  - quod idem est.
  - ipso (n.identity &q).
  - quod idem est.
  - ipso (n.exponent.multiplication &x &p &q).
Qed.

End exponent. (* Power.n0.exponent *)

(* Power.n0.distributivity *)
Theorem distributivity
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} {C : Commutative op}
      (x : A) (y : A) (a : Nat0),
      n0 op e a (op x y) = op (n0 op e a x) (n0 op e a y).
Proof.
  intros A op e M C x y a.
  match a with | | p end; simpl in |- *.
  - match (Monoid.identity &e) with | l _ end.
    ipso (Identity.symmetry &l).
  - ipso (n.distributivity &x &y &p).
Qed.

(* Power.n0.idempotence *)
Theorem idempotence
  : forall {A : Type} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : Nat0),
      ~ (a = Nat0.Zero) -> n0 op e a x = x.
Proof.
  intros A op e I x a h.
  match a with | | p end.
  - ex (&h (Identity.reflexivity Nat0.Zero)) quodlibet.
  - simpl in |- *.
    ipso (n.idempotence &x &p).
Qed.

(* Power.n0.replication *)
Theorem replication
  : forall {A : Type} {op : A -> A -> A} {e : A} {M : Monoid op e} (x : A) (a : Nat0),
      n0 op e a x = List.fold_right op e (List.replicate a x).
Proof.
  intros A op e M x a.
  match a with | | p end; simpl in |- *.
  - quod idem est.
  - ipso (n.replication &x &p).
Qed.

End n0. (* Power.n0 *)

End Power. (* Power *)
