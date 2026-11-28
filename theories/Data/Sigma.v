(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: MIT
 *)

From JW Require Import Core.All.

Local Unset Elimination Schemes.

Module Sigma. (* Sigma *)

(* A dependent sum: a [witness] of [A] together with [evidence] of [B] at that
 * witness, so the type of the second component depends on the value of the
 * first. With [B] a predicate it is a value of [A] with a proof about it.
 *)
Inductive T (A : Type) (B : A -> Type) : Type :=
  | introduction : forall (a : A), B a -> T A B.

(* [A] and [B] are read off the components and the expected type. *)
Arguments Sigma.introduction {A} {B} a b.

Abbreviation Sigma := T.

(* [forall (A : Type) (B : A -> Type) (P : Sigma A B -> Prop),
 *    (forall (a : A) (b : B a), P (introduction a b)) -> forall (s : Sigma A B), P s]
 *)
Definition induction
  : forall (A : Type) (B : A -> Type) (P : Sigma A B -> Prop),
      (forall (a : A) (b : B a), P (Sigma.introduction a b)) ->
      forall (s : Sigma A B), P s
  := fun (A : Type) (B : A -> Type) (P : Sigma A B -> Prop)
      (step : forall (a : A) (b : B a), P (Sigma.introduction a b))
      (s : Sigma A B) .
      match s with
      | Sigma.introduction a b => step a b
      end.

(* [forall {A : Type} {B : A -> Type}, Sigma A B -> A] *)
Definition witness := fun {A : Type} {B : A -> Type} (s : Sigma A B) .
  match s return A with
  | Sigma.introduction a _ => a
  end.

(* [forall {A : Type} {B : A -> Type} (s : Sigma A B), B (witness s)] *)
Definition evidence := fun {A : Type} {B : A -> Type} (s : Sigma A B) .
  match s return B (witness s) with
  | Sigma.introduction _ b => b
  end.

End Sigma. (* Sigma *)

Abbreviation Sigma := Sigma.T.
