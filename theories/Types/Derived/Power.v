(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Semi.Group.
From JW Require Import Core.All.
From JW Require Import Types.Collection.List.
From JW Require Import Types.Derived.Support.
From JW Require Import Types.Number.Nat.
From JW Require Import Types.Number.Nat0.
From JW Require Import Types.Typeclass.Ordered.

Import Nat.Fast.Bits.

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

(* [op y y], a function so that [y] is computed once. *)
(* [forall {A : Type}, (A -> A -> A) -> A -> A] *)
Definition square := fun {A : Type} (op : A -> A -> A) (y : A) . op y y.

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
  : forall {A : Type} {op : A -> A -> A} {Sg : Semi.Group op} (x : A) (a : Nat) (b : Nat),
      op (n op a x) (n op b x) = n op (a + b)%n x.
Proof.
  intros A op Sg x a b.
  match a with | | a' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz (Semi.Group.associativity &x (n &op &a' &x) (n &op &b &x)), &IH in |- *.
    quod idem est.
Qed.

(* Power.n.exponent.multiplication *)
Theorem multiplication
  : forall {A : Type} {op : A -> A -> A} {Sg : Semi.Group op} (x : A) (a : Nat) (b : Nat),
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
  : forall {A : Type} {op : A -> A -> A} {Sg : Semi.Group op} {C : Commutative op}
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

(* Power.n.specialization *)
Theorem specialization
  : forall (m : Nat) (k : Nat), n Nat.mul k m = Nat.power m k.
Proof.
  intros m k.
  match k with | | k' by IH end per Nat.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    quod idem est.
Qed.

(* As [n], squaring once per bit of [k], so that it costs as many steps as
 * [k] has bits.
 *)
(* [forall {A : Type}, (A -> A -> A) -> Nat.Fast -> A -> A] *)
Fixpoint fast {A : Type} (op : A -> A -> A) (k : Nat.Fast) (x : A) : A :=
  match k with
  | Nat.Fast.Unity   => x
  | (k' :: 0)%nat_fast => square op (fast op k' x)
  | (k' :: 1)%nat_fast => op x (square op (fast op k' x))
  end.

Module fast. (* Power.n.fast *)

(* Squaring regroups the operands, so the agreement with [n] needs
 * associativity.
 *)
(* Power.n.fast.conversion *)
Theorem conversion
  : forall {A : Type} {op : A -> A -> A} {Sg : Semi.Group op} (x : A) (k : Nat.Fast),
      fast op k x = n op (Nat.Fast.convert.into.nat k) x.
Proof.
  intros A op Sg x k.
  match k with | | k' by IH | k' by IH end per Nat.Fast.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    simpl square in |- *.
    leibniz &IH in |- *.
    ipso (n.exponent.addition &x (Nat.Fast.convert.into.nat &k') (Nat.Fast.convert.into.nat &k')).
  - simpl in |- *.
    simpl square in |- *.
    leibniz &IH in |- *.
    leibniz (n.exponent.addition &x (Nat.Fast.convert.into.nat &k') (Nat.Fast.convert.into.nat &k'))
      in |- *.
    quod idem est.
Qed.

(* Unlike [conversion], this needs no associativity: each square of [x] is
 * [x] already.
 *)
(* Power.n.fast.idempotence *)
Theorem idempotence
  : forall {A : Type} {op : A -> A -> A} {I : Idempotent op} (x : A) (k : Nat.Fast),
      fast op k x = x.
Proof.
  intros A op I x k.
  match k with | | k' by IH | k' by IH end per Nat.Fast.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    simpl square in |- *.
    leibniz &IH in |- *.
    ipso (Idempotent.idempotence &x).
  - simpl in |- *.
    simpl square in |- *.
    leibniz &IH in |- *.
    leibniz (Idempotent.idempotence &x) in |- *.
    ipso (Idempotent.idempotence &x).
Qed.

(* Power.n.fast.specialization *)
Theorem specialization
  : forall (m : Nat.Fast) (k : Nat.Fast), fast Nat.Fast.mul k m = Nat.Fast.power m k.
Proof.
  intros m k.
  match k with | | k' by IH | k' by IH end per Nat.Fast.induction.
  - simpl in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    simpl square, Nat.Fast.square in |- *.
    quod idem est.
  - simpl in |- *.
    leibniz &IH in |- *.
    simpl square, Nat.Fast.square in |- *.
    quod idem est.
Qed.

End fast. (* Power.n.fast *)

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

(* Under an idempotent operation only whether the count is [0] matters, so
 * the count can be replaced by its indicator. The indicator reduces on [0]
 * and on [Nat0.Positive p] alike, its test being [Ordered.equal_to
 * Nat0.compare], so each case holds by computation.
 *)
(* Power.n0.support *)
Theorem support
  : forall {A : Type} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : Nat0),
      n0 op e a x = n0 op e (Support.indicator Nat0.Zero (Nat0.Positive Nat.One) a) x.
Proof.
  intros A op e I x a.
  match a with | | p end.
  - ipso (Identity.reflexivity (n0 &op &e Nat0.Zero &x)).
  - ipso (n.idempotence &x &p).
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

(* Power.n0.specialization *)
Theorem specialization
  : forall (m : Nat0) (k : Nat0),
      n0 Nat0.mul (Nat0.Positive Nat.One) k m = Nat0.power m k.
Proof.
  intros m k.
  match k with | | q end.
  - simpl in |- *.
    quod idem est.
  - simpl n0, Nat0.power in |- *.
    match m with | | p end.
    + match q with | | q' end; simpl in |- *; quod idem est.
    + match q with | | q' by IH end per Nat.induction.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        leibniz &IH in |- *.
        simpl in |- *.
        quod idem est.
Qed.

(* As [n0], with the count in binary. *)
(* [forall {A : Type}, (A -> A -> A) -> A -> Nat0.Fast -> A -> A] *)
Definition fast := fun {A : Type} (op : A -> A -> A) (e : A) (k : Nat0.Fast) (x : A) .
  match k with
  | Nat0.Fast.Zero       => e
  | Nat0.Fast.Positive p => n.fast op p x
  end.

Module fast. (* Power.n0.fast *)

(* Power.n0.fast.conversion *)
Theorem conversion
  : forall {A : Type} {op : A -> A -> A} {e : A} {Sg : Semi.Group op} (x : A) (k : Nat0.Fast),
      fast op e k x = n0 op e (Nat0.Fast.convert.into.nat0 k) x.
Proof.
  intros A op e Sg x k.
  match k with | | p end; simpl in |- *.
  - quod idem est.
  - ipso (n.fast.conversion &x &p).
Qed.

(* Power.n0.fast.idempotence *)
Theorem idempotence
  : forall {A : Type} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : Nat0.Fast),
      ~ (a = Nat0.Fast.Zero) -> fast op e a x = x.
Proof.
  intros A op e I x a h.
  match a with | | p end.
  - ex (&h (Identity.reflexivity Nat0.Fast.Zero)) quodlibet.
  - simpl in |- *.
    ipso (n.fast.idempotence &x &p).
Qed.

(* As [n0.support], the indicator of a [Nat0.Fast] reducing on [0] and on
 * [Nat0.Fast.Positive p] alike through [Ordered.equal_to Nat0.Fast.compare].
 *)
(* Power.n0.fast.support *)
Theorem support
  : forall {A : Type} {op : A -> A -> A} {e : A} {I : Idempotent op} (x : A) (a : Nat0.Fast),
      fast op e a x = fast op e (Support.indicator Nat0.Fast.Zero (Nat0.Fast.Positive Nat.Fast.Unity) a) x.
Proof.
  intros A op e I x a.
  match a with | | p end.
  - ipso (Identity.reflexivity (fast &op &e Nat0.Fast.Zero &x)).
  - ipso (n.fast.idempotence &x &p).
Qed.

(* Power.n0.fast.specialization *)
Theorem specialization
  : forall (m : Nat0.Fast) (k : Nat0.Fast),
      fast Nat0.Fast.mul (Nat0.Fast.Positive Nat.Fast.Unity) k m = Nat0.Fast.power m k.
Proof.
  intros m k.
  match k with | | q end.
  - simpl in |- *.
    quod idem est.
  - simpl fast, Nat0.Fast.power in |- *.
    match m with | | p end.
    + match q with | | q' by IH | q' by IH end per Nat.Fast.induction.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        leibniz &IH in |- *.
        ipso (Identity.reflexivity _).
      * simpl in |- *.
        quod idem est.
    + match q with | | q' by IH | q' by IH end per Nat.Fast.induction.
      * simpl in |- *.
        quod idem est.
      * simpl in |- *.
        leibniz &IH in |- *.
        ipso (Identity.reflexivity _).
      * simpl in |- *.
        leibniz &IH in |- *.
        ipso (Identity.reflexivity _).
Qed.

End fast. (* Power.n0.fast *)

End n0. (* Power.n0 *)

End Power. (* Power *)
