(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Idempotent. (* Idempotent *)

Class T {A : Type} (op : A -> A -> A) : Prop :=
  { idempotence
    : forall (x : A), op x x = x }.

Abbreviation Idempotent := T.

End Idempotent. (* Idempotent *)

Abbreviation Idempotent := Idempotent.T.
