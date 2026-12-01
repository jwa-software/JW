(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.AbelianGroup.
From JW Require Import Algebra.AbelianMonoid.
From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Group.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Monoid.
From JW Require Import Algebra.Ring.
From JW Require Import Algebra.Semigroup.
From JW Require Import Algebra.Semiring.
From JW Require Import Core.All.

Local Unset Elimination Schemes.

Module Bool. (* Bool *)

(* [true] first: [if] takes the first constructor as its [then] branch. *)
Inductive T : Type :=
  | true  : T
  | false : T.

Abbreviation Bool := T.

(* [Bool -> Bool] *)
Definition negate := fun (b : Bool) .
  match b with
  | true  => false
  | false => true
  end.

Notation "! b" := (negate b) (only parsing)
  : jw_bool_scope.

(* [Bool -> Bool -> Bool] *)
Definition and := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => b2
  | false => false
  end.

Notation "b1 && b2" := (and b1 b2) (only parsing)
  : jw_bool_scope.

(* [Bool -> Bool -> Bool] *)
Definition or := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => true
  | false => b2
  end.

Notation "b1 || b2" := (or b1 b2) (only parsing)
  : jw_bool_scope.

(* [Bool -> Bool -> Bool] *)
Definition xor := fun (b1 : Bool) (b2 : Bool) .
  match b1 with
  | true  => negate b2
  | false => b2
  end.

Notation "b1 ^^ b2" := (xor b1 b2) (only parsing)
  : jw_bool_scope.

(* [Bool -> Bool -> Bool] *)
Definition test := fun (b1 : Bool) (b2 : Bool) .
  match b1, b2 with
  | true,  true  => true
  | false, false => true
  | _,     _     => false
  end.

(* [true] when the two are equal. *)
(* [Bool -> Bool -> Bool] *)
Definition equivalent := fun (b1 : Bool) (b2 : Bool) . test b1 b2.

(* [true] when the two differ. *)
(* [Bool -> Bool -> Bool] *)
Definition discern := fun (b1 : Bool) (b2 : Bool) . negate (test b1 b2).

Local Open Scope jw_bool_scope.

Module distinctness. (* distinctness *)

(* distinctness.forward *)
Theorem forward : ~ (true = false).
Proof.
  simpl (~ _) in |- *.
  intro e.
  ex e quodlibet.
Qed.

(* distinctness.backward *)
Theorem backward : ~ (false = true).
Proof.
  simpl (~ _) in |- *.
  intro e.
  ex e quodlibet.
Qed.

End distinctness. (* distinctness *)

(* distinctness *)
Theorem distinctness : ~ (true = false) /\ ~ (false = true).
Proof.
  divide et impera.
  - ipso distinctness.forward.
  - ipso distinctness.backward.
Qed.

Module negation. (* negation *)

(* negation.involution *)
Theorem involution : forall (b : Bool), ! ! b = b.
Proof.
  intros b.
  match b with | | end; simpl in |- *; quod idem est.
Qed.

Module de_morgan. (* negation.de_morgan *)

(* An equation both ways, where [Negation.de_morgan.conjunction] holds one way
 * only: a [Bool] is already decided.
 *)
(* negation.de_morgan.conjunction *)
Theorem conjunction
  : forall (b1 : Bool) (b2 : Bool), ! (b1 && b2) = ! b1 || ! b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl in |- *; quod idem est.
Qed.

(* negation.de_morgan.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool), ! (b1 || b2) = ! b1 && ! b2.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl in |- *; quod idem est.
Qed.

End de_morgan. (* negation.de_morgan *)

End negation. (* negation *)

Module conjunction. (* conjunction *)

(* conjunction.associativity *)
Theorem associativity
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 && b2) && b3 = b1 && (b2 && b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; simpl in |- *; quod idem est.
Qed.

(* conjunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bool) (b2 : Bool), b1 && b2 = b2 && b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl in |- *; quod idem est.
Qed.

(* conjunction.identity *)
Theorem identity
  : forall (b : Bool), (true && b = b) /\ (b && true = b).
Proof.
  intros b.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (conjunction.commutativity b true) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* conjunction.idempotence *)
Theorem idempotence : forall (b : Bool), b && b = b.
Proof.
  intros b.
  match b with | | end; simpl in |- *; quod idem est.
Qed.

(* conjunction.annihilation *)
Theorem annihilation
  : forall (b : Bool), (false && b = false) /\ (b && false = false).
Proof.
  intros b.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - match b with | | end; simpl in |- *; quod idem est.
Qed.

(* conjunction.integrality *)
Theorem integrality
  : forall (b1 : Bool) (b2 : Bool), b1 && b2 = false -> b1 = false \/ b2 = false.
Proof.
  intros b1 b2 e.
  match b1 with | | end.
  - match b2 with | | end.
    + simpl in e.
      ex e quodlibet.
    + ipso (disjoin _, (Identity.reflexivity false)).
  - ipso (disjoin (Identity.reflexivity false), _).
Qed.

Module truth. (* conjunction.truth *)

(* conjunction.truth.specification *)
Theorem specification
  : forall (b1 : Bool) (b2 : Bool), b1 && b2 = true <-> b1 = true /\ b2 = true.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera.
    + intro e.
      ipso (conjoin (Identity.reflexivity true), (Identity.reflexivity true)).
    + intro h.
      quod idem est.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | _ e end.
      ex &e quodlibet.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
  - divide et impera.
    + intro e.
      ex &e quodlibet.
    + intro h.
      match &h with | e _ end.
      ex &e quodlibet.
Qed.

End truth. (* conjunction.truth *)

Module left. (* conjunction.left *)

Module distributivity. (* conjunction.left.distributivity *)

Module over. (* conjunction.left.distributivity.over *)

(* conjunction.left.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 && (b2 ^^ b3) = (b1 && b2) ^^ (b1 && b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; simpl in |- *; quod idem est.
Qed.

(* conjunction.left.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      b1 && (b2 || b3) = (b1 && b2) || (b1 && b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; simpl in |- *; quod idem est.
Qed.

End over. (* conjunction.left.distributivity.over *)

End distributivity. (* conjunction.left.distributivity *)

End left. (* conjunction.left *)

Module right. (* conjunction.right *)

Module distributivity. (* conjunction.right.distributivity *)

Module over. (* conjunction.right.distributivity.over *)

(* conjunction.right.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b2 ^^ b3) && b1 = (b2 && b1) ^^ (b3 && b1).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; simpl in |- *; quod idem est.
Qed.

(* conjunction.right.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b2 || b3) && b1 = (b2 && b1) || (b3 && b1).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; simpl in |- *; quod idem est.
Qed.

End over. (* conjunction.right.distributivity.over *)

End distributivity. (* conjunction.right.distributivity *)

End right. (* conjunction.right *)

Module distributivity. (* conjunction.distributivity *)

Module over. (* conjunction.distributivity.over *)

(* conjunction.distributivity.over.sejunction *)
Theorem sejunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 && (b2 ^^ b3) = (b1 && b2) ^^ (b1 && b3))
    /\ ((b2 ^^ b3) && b1 = (b2 && b1) ^^ (b3 && b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.sejunction  b1 b2 b3).
  - ipso (conjunction.right.distributivity.over.sejunction b1 b2 b3).
Qed.

(* conjunction.distributivity.over.disjunction *)
Theorem disjunction
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 && (b2 || b3) = (b1 && b2) || (b1 && b3))
    /\ ((b2 || b3) && b1 = (b2 && b1) || (b3 && b1)).
Proof.
  intros b1 b2 b3.
  divide et impera.
  - ipso (conjunction.left.distributivity.over.disjunction  b1 b2 b3).
  - ipso (conjunction.right.distributivity.over.disjunction b1 b2 b3).
Qed.

End over. (* conjunction.distributivity.over *)

End distributivity. (* conjunction.distributivity *)

End conjunction. (* conjunction *)

Module disjunction. (* disjunction *)

(* disjunction.associativity *)
Theorem associativity
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 || b2) || b3 = b1 || (b2 || b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; simpl in |- *; quod idem est.
Qed.

(* disjunction.commutativity *)
Theorem commutativity : forall (b1 : Bool) (b2 : Bool), b1 || b2 = b2 || b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl in |- *; quod idem est.
Qed.

(* disjunction.identity *)
Theorem identity
  : forall (b : Bool), (false || b = b) /\ (b || false = b).
Proof.
  intros b.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (disjunction.commutativity b false) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* disjunction.idempotence *)
Theorem idempotence : forall (b : Bool), b || b = b.
Proof.
  intros b.
  match b with | | end; simpl in |- *; quod idem est.
Qed.

(* disjunction.conicality *)
Theorem conicality
  : forall (b1 : Bool) (b2 : Bool), b1 || b2 = false -> b1 = false /\ b2 = false.
Proof.
  intros b1 b2 e.
  match b1 with | | end; match b2 with | | end; simpl in e.
  - ex e quodlibet.
  - ex e quodlibet.
  - ex e quodlibet.
  - divide et impera.
    + quod idem est.
    + quod idem est.
Qed.

End disjunction. (* disjunction *)

Module sejunction. (* sejunction *)

(* sejunction.associativity *)
Theorem associativity
  : forall (b1 : Bool) (b2 : Bool) (b3 : Bool),
      (b1 ^^ b2) ^^ b3 = b1 ^^ (b2 ^^ b3).
Proof.
  intros b1 b2 b3.
  match b1 with | | end; match b2 with | | end; match b3 with | | end; simpl in |- *; quod idem est.
Qed.

(* sejunction.commutativity *)
Theorem commutativity
  : forall (b1 : Bool) (b2 : Bool), b1 ^^ b2 = b2 ^^ b1.
Proof.
  intros b1 b2.
  match b1 with | | end; match b2 with | | end; simpl in |- *; quod idem est.
Qed.

(* sejunction.identity *)
Theorem identity
  : forall (b : Bool), (false ^^ b = b) /\ (b ^^ false = b).
Proof.
  intros b.
  divide et impera.
  - simpl in |- *.
    quod idem est.
  - leibniz (sejunction.commutativity b false) in |- *.
    simpl in |- *.
    quod idem est.
Qed.

(* sejunction.irreflexivity *)
Theorem irreflexivity : forall (b : Bool), b ^^ b = false.
Proof.
  intros b.
  match b with | | end; simpl in |- *; quod idem est.
Qed.

(* sejunction.inverse *)
Theorem inverse
  : forall (b : Bool), (b ^^ b = false) /\ (b ^^ b = false).
Proof.
  intros b.
  divide et impera; ipso (sejunction.irreflexivity b).
Qed.

End sejunction. (* sejunction *)

Module test. (* test *)

(* test.reflection *)
Theorem reflection
  : forall (b1 : Bool) (b2 : Bool), test b1 b2 = true <-> b1 = b2.
Proof.
  intros b1 b2.
  match &b1 with | | end; match &b2 with | | end; simpl in |- *.
  - divide et impera; intro e; quod idem est.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; ex &e quodlibet.
  - divide et impera; intro e; quod idem est.
Qed.

End test. (* test *)

End Bool. (* Bool *)

Abbreviation Bool  := Bool.T.
Abbreviation true  := Bool.true.
Abbreviation false := Bool.false.

Export (notations) Bool.

Instance Bool_and_monoid
  : Monoid Bool.and true :=
  {| Monoid.semigroup      :=
      {| Semigroup.associativity := Bool.conjunction.associativity |}
   ; Monoid.identity       := Bool.conjunction.identity |}.

Instance Bool_or_monoid
  : Monoid Bool.or false :=
  {| Monoid.semigroup      :=
      {| Semigroup.associativity := Bool.disjunction.associativity |}
   ; Monoid.identity       := Bool.disjunction.identity |}.

Instance Bool_xor_monoid
  : Monoid Bool.xor false :=
  {| Monoid.semigroup      :=
      {| Semigroup.associativity := Bool.sejunction.associativity |}
   ; Monoid.identity       := Bool.sejunction.identity |}.

Instance Bool_and_commutative
  : Commutative Bool.and :=
  {| Commutative.commutativity := Bool.conjunction.commutativity |}.

Instance Bool_or_commutative
  : Commutative Bool.or :=
  {| Commutative.commutativity := Bool.disjunction.commutativity |}.

Instance Bool_xor_commutative
  : Commutative Bool.xor :=
  {| Commutative.commutativity := Bool.sejunction.commutativity |}.

Instance Bool_and_idempotent
  : Idempotent Bool.and :=
  {| Idempotent.idempotence := Bool.conjunction.idempotence |}.

Instance Bool_or_idempotent
  : Idempotent Bool.or :=
  {| Idempotent.idempotence := Bool.disjunction.idempotence |}.

Instance Bool_xor_group
  : Group Bool.xor false (fun (b : Bool) . b) :=
  {| Group.monoid  := Bool_xor_monoid
   ; Group.inverse := Bool.sejunction.inverse |}.

Instance Bool_xor_abelian_group
  : AbelianGroup Bool.xor false (fun (b : Bool) . b) :=
  {| AbelianGroup.group       := Bool_xor_group
   ; AbelianGroup.commutative := Bool_xor_commutative |}.

Instance Bool_ring
  : Ring Bool.xor false (fun (b : Bool) . b) Bool.and true :=
  {| Ring.abelian_group  := Bool_xor_abelian_group
   ; Ring.monoid         := Bool_and_monoid
   ; Ring.distributivity := Bool.conjunction.distributivity.over.sejunction |}.

(* The sum is [or] here, where [Bool_ring] takes [xor]: the two share the
 * product [and].
 *)
Instance Bool_or_and_semiring
  : Semiring Bool.or false Bool.and true :=
  {| Semiring.abelian_monoid :=
      {| AbelianMonoid.monoid      := Bool_or_monoid
       ; AbelianMonoid.commutative := Bool_or_commutative |}
   ; Semiring.monoid         := Bool_and_monoid
   ; Semiring.distributivity := Bool.conjunction.distributivity.over.disjunction
   ; Semiring.annihilation   := Bool.conjunction.annihilation |}.

Instance Bool_or_and_positive_semiring
  : Semiring.Positive Bool.or false Bool.and true :=
  {| Semiring.Positive.semiring    := Bool_or_and_semiring
   ; Semiring.Positive.conicality  := Bool.disjunction.conicality
   ; Semiring.Positive.integrality := Bool.conjunction.integrality |}.
