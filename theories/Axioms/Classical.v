(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.

(* Classical logic: one axiom, excluded middle, and what follows from it. *)
Module Classical. (* Classical *)

Module excluded. (* excluded *)

(* Every proposition holds or fails. *)
(* excluded.middle *)
Axiom middle : forall (P : Prop), P \/ ~ P.

End excluded. (* excluded *)

Module negation. (* negation *)

Module double. (* negation.double *)

(* negation.double.elimination *)
Theorem elimination : forall {A : Prop}, ~ ~ A -> A.
Proof.
  intros A h.
  match (excluded.middle &A) with | a | n end.
  - ipso &a.
  - ex (&h &n) quodlibet.
Qed.

End double. (* negation.double *)

End negation. (* negation *)

(* Peirce *)
Theorem Peirce : forall {A : Prop} {B : Prop}, ((A -> B) -> A) -> A.
Proof.
  intros A B h.
  match (excluded.middle &A) with | a | n end.
  - ipso &a.
  - lemma f : &A -> &B.
    {
      intro a.
      ex (&n &a) quodlibet.
    }
    ipso (&h &f).
Qed.

Module De. (* De *)

Module Morgan. (* De.Morgan *)

(* The half of De Morgan for a conjunction that needs the axiom. *)
(* De.Morgan.conjunction *)
Theorem conjunction : forall {A : Prop} {B : Prop}, ~ (A /\ B) -> ~ A \/ ~ B.
Proof.
  intros A B h.
  match (excluded.middle &A) with | a | na end.
  - lemma nb : ~ &B.
    {
      simpl (~ _) in |- *.
      intro b.
      ipso (&h (conjoin &a, &b)).
    }
    ipso (disjoin _, &nb).
  - ipso (disjoin &na, _).
Qed.

(* De Morgan for [forall]: if not every [x] satisfies [P], some [x] fails it. *)
(* De.Morgan.universal *)
Theorem universal
  : forall (A : Type) (P : A -> Prop), ~ (forall (x : A), P x) -> forsome (x : A), ~ P x.
Proof.
  intros A P h.
  match (excluded.middle (forsome (x : &A), ~ &P x)) with | e | n end.
  - ipso &e.
  - lemma all : forall (x : &A), &P x.
    {
      intro x.
      ipso (negation.double.elimination (fun (np : ~ &P &x) . &n (Exists.introduction &x np))).
    }
    ex (&h &all) quodlibet.
Qed.

End Morgan. (* De.Morgan *)

End De. (* De *)

Module contraposition. (* contraposition *)

(* contraposition.converse *)
Theorem converse : forall {A : Prop} {B : Prop}, (~ B -> ~ A) -> A -> B.
Proof.
  intros A B h a.
  match (excluded.middle &B) with | b | nb end.
  - ipso &b.
  - ex (&h &nb &a) quodlibet.
Qed.

End contraposition. (* contraposition *)

Module conditional. (* conditional *)

(* conditional.disjunction *)
Theorem disjunction : forall {A : Prop} {B : Prop}, (A -> B) <-> ~ A \/ B.
Proof.
  intros A B.
  divide et impera.
  - intro h.
    match (excluded.middle &A) with | a | na end.
    + ipso (disjoin _, (&h &a)).
    + ipso (disjoin &na, _).
  - intro h.
    intro a.
    match &h with | na | b end.
    + ex (&na &a) quodlibet.
    + ipso &b.
Qed.

End conditional. (* conditional *)

End Classical. (* Classical *)
