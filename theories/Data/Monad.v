(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Monad. (* Monad *)

Class T (F : Type -> Type) : Type :=
  { unit
    : forall {A : Type},
      A -> F A
  ; bind
    : forall {A : Type} {B : Type},
      F A -> (A -> F B) -> F B
  ; identity
    : forall (A : Type) (B : Type) (a : A) (f : A -> F B) (m : F A),
      bind (unit a) f = f a /\ bind m (fun (x : A) . unit x) = m
  ; associativity
    : forall (A : Type) (B : Type) (C : Type) (m : F A) (f : A -> F B) (g : B -> F C),
      bind (bind m f) g = bind m (fun (a : A) . bind (f a) g) }.

Abbreviation Monad := T.

End Monad. (* Monad *)

Abbreviation Monad := Monad.T.
