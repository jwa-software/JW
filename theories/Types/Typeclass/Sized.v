(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Tactic.EX_FALSO_QUODLIBET.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Former.Assert.
From JW Require Import Types.Number.Nat0.

Module Sized. (* Sized *)

(* [F] is sized when [cardinality] counts the elements of every [F A]. It
 * states no law: a law would tie the count to another operation, and so
 * belongs to the class of that operation.
 *)
Class T (F : Type -> Type) : Type :=
  { cardinality : forall {A : Type}, F A -> Nat0 }.

Abbreviation Sized := T.

Local Open Scope jw_bool_scope.

Module test. (* test *)

(* test.empty *)
(* [forall {F : Type -> Type} {S : Sized F} {A : Type}, F A -> Bool] *)
Definition empty := fun {F : Type -> Type} {S : Sized F} {A : Type} (x : F A) .
  match cardinality x with
  | Nat0.Zero       => true
  | Nat0.Positive _ => false
  end.

Module not. (* test.not *)

(* test.not.empty *)
(* [forall {F : Type -> Type} {S : Sized F} {A : Type}, F A -> Bool] *)
Definition empty := fun {F : Type -> Type} {S : Sized F} {A : Type} (x : F A) . ! test.empty x.

End not. (* test.not *)

End test. (* test *)

Module emptiness. (* emptiness *)

(* emptiness.reflection *)
Theorem reflection
  : forall {F : Type -> Type} {S : Sized F} {A : Type}
      (x : F A),
      Assert (test.empty x) <-> cardinality x = Nat0.Zero.
Proof.
  intros F S A x.
  simpl test.empty in |- *.
  match (cardinality x) with | | p end |- c; divide et impera; simpl in |- *.
  - intro h.
    quod idem est.
  - intro e.
    ipso I.
  - intro h.
    ex h quodlibet.
  - intro e.
    ex e quodlibet.
Qed.

End emptiness. (* emptiness *)

Module inhabitation. (* inhabitation *)

(* inhabitation.reflection *)
Theorem reflection
  : forall {F : Type -> Type} {S : Sized F} {A : Type} (x : F A),
      Assert (test.not.empty x) <-> ~ (cardinality x = Nat0.Zero).
Proof.
  intros F S A x.
  simpl test.not.empty in |- *.
  let proof n := Assert.negation (test.empty x).
  let proof c := Negation.congruence (emptiness.reflection x).
  ipso (Biconditional.transitivity n c).
Qed.

End inhabitation. (* inhabitation *)

End Sized. (* Sized *)

Abbreviation Sized := Sized.T.
