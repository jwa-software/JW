(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Axioms.All.
From JW Require Import Core.All.

Definition axioms_all_delivers_excluded_middle
  : forall (P : Prop), P \/ ~ P
  := Classical.excluded.middle.

Definition axioms_all_delivers_negation_double_elimination
  : forall (A : Prop), ~ ~ A -> A
  := @Classical.negation.double.elimination.

Definition axioms_all_delivers_peirce
  : forall (A : Prop) (B : Prop), ((A -> B) -> A) -> A
  := @Classical.Peirce.

Definition axioms_all_delivers_de_morgan_conjunction
  : forall (A : Prop) (B : Prop), ~ (A /\ B) -> ~ A \/ ~ B
  := @Classical.De.Morgan.conjunction.

Definition axioms_all_delivers_de_morgan_universal
  : forall (A : Type) (P : A -> Prop), ~ (forall (x : A), P x) -> forsome (x : A), ~ P x
  := Classical.De.Morgan.universal.

Definition axioms_all_delivers_contraposition_converse
  : forall (A : Prop) (B : Prop), (~ B -> ~ A) -> A -> B
  := @Classical.contraposition.converse.

Definition axioms_all_delivers_conditional_disjunction
  : forall (A : Prop) (B : Prop), (A -> B) <-> ~ A \/ B
  := @Classical.conditional.disjunction.

Theorem axioms_all_delivers_dne
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  ipso (dne &nna).
Qed.

Theorem axioms_all_delivers_dne_as
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  dne &nna as facto.
  ipso facto.
Qed.

Theorem axioms_all_delivers_dne_turnstile
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  dne &nna |- facto.
  ipso facto.
Qed.

Theorem axioms_all_delivers_dne_in_hypothesis
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  dne in &nna.
  ipso &nna.
Qed.

Theorem axioms_all_delivers_dne_in_goal
  : forall (A : Prop), ~ ~ A -> A.
Proof.
  intros A nna.
  dne in |- *.
  ipso &nna.
Qed.

Theorem axioms_all_delivers_dne_in_refusing_a_single_negation
  : forall (A : Prop), ~ A -> ~ A.
Proof.
  intros A na.
  Fail dne in &na.
  ipso &na.
Qed.
