(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Total. (* Total *)

Class T {A : Type} (R : A -> A -> Prop) : Prop :=
  { totality
    : forall (x : A) (y : A), R x y \/ R y x }.

Abbreviation Total := T.

End Total. (* Total *)

Abbreviation Total := Total.T.
