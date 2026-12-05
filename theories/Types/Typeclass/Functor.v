(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From Principia Require Import Core.All.

Module Functor. (* Functor *)

(* Functor.T *)
Class T (F : Type -> Type) : Type :=
  { map
    : forall {A : Type} {B : Type},
      (A -> B) -> F A -> F B
  ; identity
    : forall (A : Type) (x : F A),
      map (fun (a : A) . a) x = x
  ; composition
    : forall (A : Type) (B : Type) (C : Type) (f : A -> B) (g : B -> C) (x : F A),
      map g (map f x) = map (fun (a : A) . g (f a)) x }.

Abbreviation Functor := T.

End Functor. (* Functor *)

Abbreviation Functor := Functor.T.
