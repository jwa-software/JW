(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Algebra.Commutative.
From JW Require Import Algebra.Idempotent.
From JW Require Import Algebra.Semi.Group.
From JW Require Import Core.All.
From JW Require Export Relation.Order.

Module Lattice. (* Lattice *)

(* A preorder [le] in which [meet a b] is the greatest lower bound and
 * [join a b] the least upper bound of [a] and [b].
 *)
Class T {A : Type} (le : A -> A -> Prop) (meet : A -> A -> A) (join : A -> A -> A) : Prop :=
  { pre
    :: Order.Pre le
  ; infimum
    : forall (a : A) (b : A) (c : A), le c (meet a b) <-> (le c a /\ le c b)
  ; supremum
    : forall (a : A) (b : A) (c : A), le (join a b) c <-> (le a c /\ le b c) }.

Abbreviation Lattice := T.

(* The order [le] of the lattice found for [A]. *)
(* Below *)
(* [forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> A -> A -> Prop]
 *)
Definition Below :=
  fun {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (a : A) (b : A) .
    le a b.

Notation "a [= b" := (Below a b) (only parsing)
  : jw_lattice_scope.

Local Open Scope jw_lattice_scope.

(* [a] is below [b], and [b] is not below [a]. *)
(* StrictlyBelow *)
(* [forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> A -> A -> Prop]
 *)
Definition StrictlyBelow :=
  fun {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (a : A) (b : A) .
    a [= b /\ ~ (b [= a).

Notation "a [[ b" := (StrictlyBelow a b) (only parsing)
  : jw_lattice_scope.

(* [a] and [b] are each below the other. *)
(* Equivalent *)
(* [forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A},
 *    Lattice le meet join -> A -> A -> Prop]
 *)
Definition Equivalent :=
  fun {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
    {L : Lattice le meet join} (a : A) (b : A) .
    a [= b /\ b [= a.

Module equivalence. (* equivalence *)

(* equivalence.reflexivity *)
Theorem reflexivity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A),
      Equivalent a a.
Proof.
  intros A le meet join L a.
  simpl Equivalent in |- *.
  ipso (conjoin (Reflexive.reflexivity &a), (Reflexive.reflexivity &a)).
Qed.

(* equivalence.symmetry *)
Theorem symmetry
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Equivalent a b -> Equivalent b a.
Proof.
  intros A le meet join L a b h.
  simpl Equivalent in &h |- *.
  match &h with | ab ba end.
  ipso (conjoin &ba, &ab).
Qed.

(* equivalence.transitivity *)
Theorem transitivity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      Equivalent a b -> Equivalent b c -> Equivalent a c.
Proof.
  intros A le meet join L a b c h1 h2.
  simpl Equivalent in &h1, &h2 |- *.
  match &h1 with | ab ba end.
  match &h2 with | bc cb end.
  ipso
    (conjoin
      (Transitive.transitivity &a &b &c &ab &bc),
      (Transitive.transitivity &c &b &a &cb &ba)).
Qed.

(* Under a partial order, equivalent values are equal. *)
(* equivalence.antisymmetry *)
Theorem antisymmetry
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} {P : Order.Partial le} (a : A) (b : A),
      Equivalent a b -> a = b.
Proof.
  intros A le meet join L P a b h.
  simpl Equivalent in &h.
  match &h with | ab ba end.
  ipso (Antisymmetric.antisymmetry &a &b &ab &ba).
Qed.

End equivalence. (* equivalence *)

Module meeting. (* meeting *)

Module left. (* meeting.left *)

(* meeting.left.intensivity *)
Theorem intensivity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      meet a b [= a.
Proof.
  intros A le meet join L a b.
  let proof bounds :=
    modus aequans (Lattice.infimum &a &b (&meet &a &b)), (Reflexive.reflexivity (&meet &a &b)).
  match &bounds with | below_a _ end.
  ipso &below_a.
Qed.

End left. (* meeting.left *)

Module right. (* meeting.right *)

(* meeting.right.intensivity *)
Theorem intensivity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      meet a b [= b.
Proof.
  intros A le meet join L a b.
  let proof bounds :=
    modus aequans (Lattice.infimum &a &b (&meet &a &b)), (Reflexive.reflexivity (&meet &a &b)).
  match &bounds with | _ below_b end.
  ipso &below_b.
Qed.

End right. (* meeting.right *)

(* meeting.universality *)
Theorem universality
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      c [= a -> c [= b -> c [= meet a b.
Proof.
  intros A le meet join L a b c ca cb.
  ipso (modus aequans (Lattice.infimum &a &b &c), (conjoin &ca, &cb)).
Qed.

(* meeting.commutativity *)
Theorem commutativity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Equivalent (meet a b) (meet b a).
Proof.
  intros A le meet join L a b.
  simpl Equivalent in |- *.
  divide et impera.
  - ipso
      (meeting.universality &b &a (&meet &a &b)
        (meeting.right.intensivity &a &b) (meeting.left.intensivity &a &b)).
  - ipso
      (meeting.universality &a &b (&meet &b &a)
        (meeting.right.intensivity &b &a) (meeting.left.intensivity &b &a)).
Qed.

(* meeting.associativity *)
Theorem associativity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      Equivalent (meet (meet a b) c) (meet a (meet b c)).
Proof.
  intros A le meet join L a b c.
  simpl Equivalent in |- *.
  divide et impera.
  - let proof below_a : &meet (&meet &a &b) &c [= &a :=
      Transitive.transitivity (&meet (&meet &a &b) &c) (&meet &a &b) &a
        (meeting.left.intensivity (&meet &a &b) &c) (meeting.left.intensivity &a &b).
    let proof below_b : &meet (&meet &a &b) &c [= &b :=
      Transitive.transitivity (&meet (&meet &a &b) &c) (&meet &a &b) &b
        (meeting.left.intensivity (&meet &a &b) &c) (meeting.right.intensivity &a &b).
    let proof below_c := meeting.right.intensivity (&meet &a &b) &c.
    ipso
      (meeting.universality &a (&meet &b &c) (&meet (&meet &a &b) &c)
        &below_a (meeting.universality &b &c (&meet (&meet &a &b) &c) &below_b &below_c)).
  - let proof below_a := meeting.left.intensivity &a (&meet &b &c).
    let proof below_b : &meet &a (&meet &b &c) [= &b :=
      Transitive.transitivity (&meet &a (&meet &b &c)) (&meet &b &c) &b
        (meeting.right.intensivity &a (&meet &b &c)) (meeting.left.intensivity &b &c).
    let proof below_c : &meet &a (&meet &b &c) [= &c :=
      Transitive.transitivity (&meet &a (&meet &b &c)) (&meet &b &c) &c
        (meeting.right.intensivity &a (&meet &b &c)) (meeting.right.intensivity &b &c).
    ipso
      (meeting.universality (&meet &a &b) &c (&meet &a (&meet &b &c))
        (meeting.universality &a &b (&meet &a (&meet &b &c)) &below_a &below_b) &below_c).
Qed.

(* meeting.idempotence *)
Theorem idempotence
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A),
      Equivalent (meet a a) a.
Proof.
  intros A le meet join L a.
  simpl Equivalent in |- *.
  divide et impera.
  - ipso (meeting.left.intensivity &a &a).
  - ipso (meeting.universality &a &a &a (Reflexive.reflexivity &a) (Reflexive.reflexivity &a)).
Qed.

(* meeting.monotonicity *)
Theorem monotonicity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (a' : A) (b : A) (b' : A),
      a [= a' -> b [= b' -> meet a b [= meet a' b'.
Proof.
  intros A le meet join L a a' b b' ha hb.
  ipso
    (meeting.universality &a' &b' (&meet &a &b)
      (Transitive.transitivity (&meet &a &b) &a &a' (meeting.left.intensivity &a &b) &ha)
      (Transitive.transitivity (&meet &a &b) &b &b' (meeting.right.intensivity &a &b) &hb)).
Qed.

(* meeting.absorption *)
Theorem absorption
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Equivalent (meet a (join a b)) a.
Proof.
  intros A le meet join L a b.
  simpl Equivalent in |- *.
  divide et impera.
  - ipso (meeting.left.intensivity &a (&join &a &b)).
  - let proof bounds :=
      modus aequans (Lattice.supremum &a &b (&join &a &b)), (Reflexive.reflexivity (&join &a &b)).
    match &bounds with | above_a _ end.
    ipso (meeting.universality &a (&join &a &b) &a (Reflexive.reflexivity &a) &above_a).
Qed.

End meeting. (* meeting *)

Module joining. (* joining *)

Module left. (* joining.left *)

(* joining.left.extensivity *)
Theorem extensivity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      a [= join a b.
Proof.
  intros A le meet join L a b.
  let proof bounds :=
    modus aequans (Lattice.supremum &a &b (&join &a &b)), (Reflexive.reflexivity (&join &a &b)).
  match &bounds with | above_a _ end.
  ipso &above_a.
Qed.

End left. (* joining.left *)

Module right. (* joining.right *)

(* joining.right.extensivity *)
Theorem extensivity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      b [= join a b.
Proof.
  intros A le meet join L a b.
  let proof bounds :=
    modus aequans (Lattice.supremum &a &b (&join &a &b)), (Reflexive.reflexivity (&join &a &b)).
  match &bounds with | _ above_b end.
  ipso &above_b.
Qed.

End right. (* joining.right *)

(* joining.universality *)
Theorem universality
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      a [= c -> b [= c -> join a b [= c.
Proof.
  intros A le meet join L a b c ac bc.
  ipso (modus aequans (Lattice.supremum &a &b &c), (conjoin &ac, &bc)).
Qed.

(* joining.commutativity *)
Theorem commutativity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Equivalent (join a b) (join b a).
Proof.
  intros A le meet join L a b.
  simpl Equivalent in |- *.
  divide et impera.
  - ipso
      (joining.universality &a &b (&join &b &a)
        (joining.right.extensivity &b &a) (joining.left.extensivity &b &a)).
  - ipso
      (joining.universality &b &a (&join &a &b)
        (joining.right.extensivity &a &b) (joining.left.extensivity &a &b)).
Qed.

(* joining.associativity *)
Theorem associativity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A) (c : A),
      Equivalent (join (join a b) c) (join a (join b c)).
Proof.
  intros A le meet join L a b c.
  simpl Equivalent in |- *.
  divide et impera.
  - let proof above_a := joining.left.extensivity &a (&join &b &c).
    let proof above_b : &b [= &join &a (&join &b &c) :=
      Transitive.transitivity &b (&join &b &c) (&join &a (&join &b &c))
        (joining.left.extensivity &b &c) (joining.right.extensivity &a (&join &b &c)).
    let proof above_c : &c [= &join &a (&join &b &c) :=
      Transitive.transitivity &c (&join &b &c) (&join &a (&join &b &c))
        (joining.right.extensivity &b &c) (joining.right.extensivity &a (&join &b &c)).
    ipso
      (joining.universality (&join &a &b) &c (&join &a (&join &b &c))
        (joining.universality &a &b (&join &a (&join &b &c)) &above_a &above_b) &above_c).
  - let proof above_a : &a [= &join (&join &a &b) &c :=
      Transitive.transitivity &a (&join &a &b) (&join (&join &a &b) &c)
        (joining.left.extensivity &a &b) (joining.left.extensivity (&join &a &b) &c).
    let proof above_b : &b [= &join (&join &a &b) &c :=
      Transitive.transitivity &b (&join &a &b) (&join (&join &a &b) &c)
        (joining.right.extensivity &a &b) (joining.left.extensivity (&join &a &b) &c).
    let proof above_c := joining.right.extensivity (&join &a &b) &c.
    ipso
      (joining.universality &a (&join &b &c) (&join (&join &a &b) &c)
        &above_a (joining.universality &b &c (&join (&join &a &b) &c) &above_b &above_c)).
Qed.

(* joining.idempotence *)
Theorem idempotence
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A),
      Equivalent (join a a) a.
Proof.
  intros A le meet join L a.
  simpl Equivalent in |- *.
  divide et impera.
  - ipso (joining.universality &a &a &a (Reflexive.reflexivity &a) (Reflexive.reflexivity &a)).
  - ipso (joining.left.extensivity &a &a).
Qed.

(* joining.monotonicity *)
Theorem monotonicity
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (a' : A) (b : A) (b' : A),
      a [= a' -> b [= b' -> join a b [= join a' b'.
Proof.
  intros A le meet join L a a' b b' ha hb.
  ipso
    (joining.universality &a &b (&join &a' &b')
      (Transitive.transitivity &a &a' (&join &a' &b') &ha (joining.left.extensivity &a' &b'))
      (Transitive.transitivity &b &b' (&join &a' &b') &hb (joining.right.extensivity &a' &b'))).
Qed.

(* joining.absorption *)
Theorem absorption
  : forall {A : Type} {le : A -> A -> Prop} {meet : A -> A -> A} {join : A -> A -> A}
      {L : Lattice le meet join} (a : A) (b : A),
      Equivalent (join a (meet a b)) a.
Proof.
  intros A le meet join L a b.
  simpl Equivalent in |- *.
  divide et impera.
  - ipso
      (joining.universality &a (&meet &a &b) &a
        (Reflexive.reflexivity &a) (meeting.left.intensivity &a &b)).
  - ipso (joining.left.extensivity &a (&meet &a &b)).
Qed.

End joining. (* joining *)

End Lattice. (* Lattice *)

Abbreviation Lattice := Lattice.T.

Export (notations) Lattice.

#[export] Existing Instance Lattice.pre.

(* Over a partial order, [meet] and [join] are associative, commutative and idempotent. *)
Section Operations.

Context
  {A : Type}
  {le : A -> A -> Prop}
  {meet : A -> A -> A}
  {join : A -> A -> A}
  {L : Lattice le meet join}
  {P : Order.Partial le}.

#[export] Instance Lattice_meet_semi_group
  : Semi.Group meet :=
  {| Semi.Group.associativity :=
      fun (a : A) (b : A) (c : A) .
        Lattice.equivalence.antisymmetry (meet (meet a b) c) (meet a (meet b c))
          (Lattice.meeting.associativity a b c) |}.

#[export] Instance Lattice_meet_commutative
  : Commutative meet :=
  {| Commutative.commutativity :=
      fun (a : A) (b : A) .
        Lattice.equivalence.antisymmetry (meet a b) (meet b a)
          (Lattice.meeting.commutativity a b) |}.

#[export] Instance Lattice_meet_idempotent
  : Idempotent meet :=
  {| Idempotent.idempotence :=
      fun (a : A) .
        Lattice.equivalence.antisymmetry (meet a a) a (Lattice.meeting.idempotence a) |}.

#[export] Instance Lattice_join_semi_group
  : Semi.Group join :=
  {| Semi.Group.associativity :=
      fun (a : A) (b : A) (c : A) .
        Lattice.equivalence.antisymmetry (join (join a b) c) (join a (join b c))
          (Lattice.joining.associativity a b c) |}.

#[export] Instance Lattice_join_commutative
  : Commutative join :=
  {| Commutative.commutativity :=
      fun (a : A) (b : A) .
        Lattice.equivalence.antisymmetry (join a b) (join b a)
          (Lattice.joining.commutativity a b) |}.

#[export] Instance Lattice_join_idempotent
  : Idempotent join :=
  {| Idempotent.idempotence :=
      fun (a : A) .
        Lattice.equivalence.antisymmetry (join a a) a (Lattice.joining.idempotence a) |}.

End Operations.
