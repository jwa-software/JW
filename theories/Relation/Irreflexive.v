(* SPDX-FileCopyrightText: Junzhe Wang <research@junzhewang.de>
 * SPDX-License-Identifier: PolyForm-Noncommercial-1.0.0
 *)

From JW Require Import Core.All.
From JW Require Import Core.Class.

Module Irreflexive. (* Irreflexive *)

Class T {A : Type} (R : A -> A -> Prop) : Prop :=
  { irreflexivity
    : forall (x : A), ~ R x x }.

Abbreviation Irreflexive := T.

End Irreflexive. (* Irreflexive *)

Abbreviation Irreflexive := Irreflexive.T.
