(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Types.Base.Bool.
From JW Require Import Types.Typeclass.Comparable.

Local Unset Elimination Schemes.

Module Empty.

(* The type with no element, the unit of [Coproduct]: [Empty] is to types
 * what [Falsum] is to propositions.
 *)
Inductive T : Type := .

Abbreviation Empty := T.

(* The eliminator that [match ... per] takes, written out: with no
 * constructor the [match] has no branch.
 *)
(* induction *)
(* [forall (P : Empty -> Prop) (e : Empty), P e] *)
Definition induction
  : forall (P : Empty -> Prop) (e : Empty), P e
  := fun (P : Empty -> Prop) (e : Empty) .
      match e with | end.

(* From nothing, anything: [Falsum.elimination] for [Type]. *)
(* elimination *)
(* [forall (A : Type), Empty -> A] *)
Definition elimination := fun (A : Type) (e : Empty) .
  match e return A with | end.

(* There is no element to compare, so no answer is ever given. *)
(* equal_to *)
(* [Empty -> Empty -> Bool] *)
Definition equal_to := fun (e1 : Empty) (e2 : Empty) . elimination Bool e1.

Module equality. (* equality *)

(* equality.reflection *)
Theorem reflection
  : forall (e1 : Empty) (e2 : Empty), equal_to e1 e2 = true <-> e1 = e2.
Proof.
  intros e1 e2.
  ex &e1 quodlibet.
Qed.

End equality. (* equality *)

Instance Empty_comparable
  : Comparable T :=
  {| Comparable.equal_to := equal_to
   ; Comparable.reflection := equality.reflection |}.

End Empty.

Abbreviation Empty := Empty.T.

Existing Instance Empty.Empty_comparable.
